theory Reachability imports Bigstep begin

definition heap_edge where
  "heap_edge h i j \<longleftrightarrow> (\<exists>u f. gget h i = Some u \<and> gget (fields_map u) f = Some (Iot j) \<and> j < length h)"
inductive reachable :: "pheap \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for h where
  r_self: "i < length h \<Longrightarrow> reachable h i i"
| r_step: "heap_edge h i j \<Longrightarrow> reachable h i j"
| r_chain: "reachable h i j \<Longrightarrow> reachable h j k \<Longrightarrow> reachable h i k"
lemmas heap_edge_reachable = r_step
lemma heap_edge_target_dom: "heap_edge h i j \<Longrightarrow> j < length h"
  by (auto simp: heap_edge_def)
lemma reachable_source_dom: "reachable h i j \<Longrightarrow> i < length h"
  by (induction rule: reachable.induct) (auto simp: heap_edge_def dest: gget_dom)

inductive edge_path :: "pheap \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" for h where
  path_nil: "edge_path h i i []"
| path_cons: "heap_edge h i j \<Longrightarrow> edge_path h j k xs \<Longrightarrow> edge_path h i k (j # xs)"
lemma edge_path_app:
  "edge_path h i j xs \<Longrightarrow> edge_path h j k ys \<Longrightarrow> edge_path h i k (xs @ ys)"
  by (induction rule: edge_path.induct) (auto intro: path_cons)
lemma edge_path_tail: "edge_path h i k (j # xs) \<Longrightarrow> edge_path h j k xs"
  by (cases rule: edge_path.cases) auto
lemma reachable_edge_path: "reachable h i j \<Longrightarrow> \<exists>xs. edge_path h i j xs"
  by (induction rule: reachable.induct) (meson edge_path_app path_nil path_cons)+
lemma edge_path_suffix:
  "edge_path h i k xs \<Longrightarrow> i # xs = ps @ j # ys \<Longrightarrow> edge_path h j k ys"
  by (induction ps arbitrary: i xs) (auto elim: edge_path.cases)
lemma edge_path_simplify:
  "edge_path h i j xs \<Longrightarrow> \<exists>ys. edge_path h i j ys \<and> distinct (i # ys)"
proof (induction rule: edge_path.induct)
  case (path_nil i)
  then show ?case using edge_path.path_nil by force
next
  case (path_cons i j k xs)
  obtain ys where p: "edge_path h j k ys" and d: "distinct (j # ys)" using path_cons.IH by blast
  show ?case
  proof (cases "i \<in> set (j # ys)")
    case True
    obtain pre bs where eq: "j # ys = pre @ i # bs" using split_list[OF True] by blast
    have "distinct (i # bs)" using d unfolding eq by simp
    then show ?thesis using edge_path_suffix[OF p eq] by blast
  next
    case False
    then show ?thesis using edge_path.path_cons[OF path_cons.hyps(1) p] d by auto
  qed
qed
lemma edge_path_nodes_dom:
  "edge_path h i j xs \<Longrightarrow> i < length h \<Longrightarrow> list_all (\<lambda>x. x < length h) (i # xs)"
  by (induction rule: edge_path.induct) (auto dest: heap_edge_target_dom)
lemma simple_edge_path_length:
  assumes p: "edge_path h i j xs" and d: "distinct (i # xs)" and i: "i < length h"
  shows "length xs < length h"
proof -
  have "set (i # xs) \<subseteq> {..<length h}" using edge_path_nodes_dom[OF p i] by (auto simp: list_all_iff)
  then have "card (set (i # xs)) \<le> card {..<length h}" by (rule card_mono[OF finite_lessThan])
  then show ?thesis by (simp only: distinct_card[OF d] card_lessThan length_Cons)
qed

fun reachable_in where
  "reachable_in h 0 i j = (i = j)"
| "reachable_in h (Suc n) i j = (i = j \<or> (\<exists>k. heap_edge h i k \<and> reachable_in h n k j))"
lemma edge_path_reachable_in:
  "edge_path h i j xs \<Longrightarrow> length xs \<le> n \<Longrightarrow> reachable_in h n i j"
  by (induction arbitrary: n rule: edge_path.induct; case_tac n; auto)
lemma reachable_in_reachable:
  "i < length h \<Longrightarrow> reachable_in h n i j \<Longrightarrow> reachable h i j"
  by (induction n arbitrary: i) (auto intro: r_self, meson r_chain r_step heap_edge_target_dom)

lemma exists_in_list_dec: "list_ex P xs = (\<exists>x\<in>set xs. P x)"
  by (induction xs) auto
fun equal_value where
  "equal_value Null_a Null_a = True"
| "equal_value (Iot i) (Iot j) = (i = j)"
| "equal_value _ _ = False"
lemma value_eq_dec: "equal_value x y = (x = y)"
  by (cases x; cases y; simp)
lemma heap_edge_dec [code]:
  "heap_edge h i j = (j < length h \<and> (case gget h i of None \<Rightarrow> False
     | Some u \<Rightarrow> list_ex (equal_value (Iot j)) (fields_map u)))"
  by (auto simp: heap_edge_def exists_in_list_dec value_eq_dec gget_def in_set_conv_nth split: if_splits)
fun search_heap where
  "search_heap h 0 i j = (i = j)"
| "search_heap h (Suc n) i j = (i = j \<or> list_ex (\<lambda>k. heap_edge h i k \<and> search_heap h n k j) [0..<length h])"
lemma search_correct: "search_heap h n i j = reachable_in h n i j"
proof -
  have bounded: "(\<exists>k\<in>{0..<length h}. heap_edge h i k \<and> P k) = (\<exists>k. heap_edge h i k \<and> P k)" for i P
    by (meson atLeastLessThan_iff heap_edge_target_dom le0)
  show ?thesis by (induction n arbitrary: i) (simp_all add: exists_in_list_dec bounded)
qed
lemma reachable_dec [code]:
  "reachable h i j = (i < length h \<and> search_heap h (length h) i j)"
proof
  assume r: "reachable h i j"
  obtain xs where p: "edge_path h i j xs" and d: "distinct (i # xs)"
    using reachable_edge_path[OF r] edge_path_simplify by blast
  have i: "i < length h" using reachable_source_dom r by blast
  show "i < length h \<and> search_heap h (length h) i j"
    using i simple_edge_path_length[OF p d i] by (simp add: search_correct edge_path_reachable_in[OF p] less_imp_le)
next
  show "i < length h \<and> search_heap h (length h) i j \<Longrightarrow> reachable h i j"
    by (auto simp: search_correct intro: reachable_in_reachable)
qed

inductive reachable_abs :: "class_table \<Rightarrow> pheap \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for t h where
  abs_self: "i < length h \<Longrightarrow> reachable_abs t h i i"
| abs_step: "j < length h \<Longrightarrow> gget h i = Some (Obj (q,c) vs) \<Longrightarrow> gget vs n = Some (Iot j) \<Longrightarrow>
    sf_mutability_rel t c n RDM_f \<or> sf_mutability_rel t c n Imm_f \<Longrightarrow>
    sf_assignability_rel t c n RDA \<or> sf_assignability_rel t c n Final \<Longrightarrow> reachable_abs t h i j"
| abs_chain: "reachable_abs t h i j \<Longrightarrow> reachable_abs t h j k \<Longrightarrow> reachable_abs t h i k"
definition initial_reachable where
  "initial_reachable h r j \<longleftrightarrow> (\<exists>x i. gget r x = Some (Iot i) \<and> reachable h i j)"

lemma cycle_test:
  "reachable [Obj (Mut_r,0) [Iot 1],Obj (Mut_r,0) [Iot 0]] 0 1"
  by code_simp
lemma cycle_miss:
  "\<not> reachable [Obj (Mut_r,0) [Iot 0], Obj (Imm_r,0) []] 0 1"
  by code_simp
lemma dangling_test: "\<not> reachable [Obj (Mut_r,0) [Iot 5]] 0 5"
  by code_simp
lemma absent_test: "\<not> reachable [] 0 0"
  by code_simp
lemma two_edges:
  "reachable [Obj (Imm_r,1) [Iot 1], Obj (Mut_r,1) [Null_a,Iot 2], Obj (Mut_r,1) []] 0 2"
  by code_simp

end
