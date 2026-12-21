theory Helpers imports PicoSyntax begin

definition gget :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "gget xs i = (if i < length xs then Some (xs ! i) else None)"

abbreviation find_class :: "class_table \<Rightarrow> nat \<Rightarrow> class_def option" where
  "find_class \<equiv> gget"

definition class_bound where
  "class_bound ct i = map_option (class_qualifier \<circ> csig) (find_class ct i)"

fun mapM :: "('a \<Rightarrow> 'b option) \<Rightarrow> 'a list \<Rightarrow> 'b list option" where
  "mapM f [] = Some []"
| "mapM f (i # is) = (case f i of None \<Rightarrow> None
    | Some x \<Rightarrow> map_option (Cons x) (mapM f is))"

abbreviation lookup_list where "lookup_list xs \<equiv> mapM (gget xs)"

lemma static_getType_list_preserves_length:
  "lookup_list (s :: s_env) args = Some ts \<Longrightarrow> length ts = length args"
  by (induction args arbitrary: ts) (auto split: option.splits)

lemma update_same: "i < length xs \<Longrightarrow> gget (xs[i := v]) i = Some v"
  by (simp add: gget_def)
lemma update_diff: "i \<noteq> j \<Longrightarrow> gget (xs[i := v]) j = gget xs j"
  by (simp add: gget_def)
lemma update_length: "length (xs[i := v]) = length xs"
  by simp
lemma gget_dom: "gget xs i = Some x \<Longrightarrow> i < length xs"
  by (auto simp: gget_def split: if_splits)
lemma gget_not_dom: "gget xs i = None \<Longrightarrow> length xs \<le> i"
  by (auto simp: gget_def split: if_splits)
lemma gget_Some: "i < length xs \<Longrightarrow> \<exists>x. gget xs i = Some x"
  by (simp add: gget_def)

lemmas runtime_getObj_update_same = update_same[where 'a=obj]
lemmas runtime_getVal_update_same = update_same[where 'a=pvalue]
lemmas runtime_getObj_update_diff = update_diff[where 'a=obj]
lemmas runtime_getVal_update_diff = update_diff[where 'a=pvalue]
lemmas runtime_getObj_dom = gget_dom[where 'a=obj]
lemmas runtime_getObj_not_dom = gget_not_dom[where 'a=obj]
lemmas getVal_dom = gget_dom[where 'a=pvalue]
lemmas getVal_not_dom = gget_not_dom[where 'a=pvalue]
lemmas runtime_getVal_dom = getVal_dom
lemmas runtime_getVal_not_dom = getVal_not_dom
lemmas static_getType_dom = gget_dom[where 'a=qualified_type]
lemmas static_getType_not_dom = gget_not_dom[where 'a=qualified_type]
lemmas find_class_dom = gget_dom[where 'a=class_def]
lemmas find_class_Some = gget_Some[where 'a=class_def]
lemmas nth_error_Some_exists = gget_Some

lemma runtime_getObj_Some: "i < length h \<Longrightarrow> \<exists>c vs. gget h i = Some (Obj c vs)"
  by (cases "h ! i") (auto simp: gget_def)

lemma gget_last: "gget (xs @ [x]) (length xs) = Some x"
  by (simp add: gget_def)
lemma gget_last2: "i < length xs \<Longrightarrow> gget (xs @ [x]) i = gget xs i"
  by (simp add: gget_def nth_append)
lemmas runtime_getObj_last = gget_last[where x="Obj c vs" for c vs]
lemmas runtime_getObj_last2 = gget_last2[where x="Obj c vs" for c vs]
lemmas static_getType_last = gget_last[where 'a=qualified_type]
lemmas runtime_getVal_last = gget_last[where 'a=pvalue]
lemmas runtime_getVal_last2 = gget_last2[where 'a=pvalue]

lemma Forall_nth_error:
  "list_all P xs \<Longrightarrow> gget xs i = Some x \<Longrightarrow> P x"
  by (auto simp: list_all_iff gget_def split: if_splits)
lemma Forall_update:
  "list_all P xs \<Longrightarrow> P x \<Longrightarrow> i < length xs \<Longrightarrow> list_all P (xs[i := x])"
  using set_update_subset_insert[of xs i x] by (auto simp: list_all_iff)
lemma Forall2_nth_error:
  "list_all2 P xs ys \<Longrightarrow> gget xs i = Some x \<Longrightarrow> gget ys i = Some y \<Longrightarrow> P x y"
  by (auto simp: list_all2_conv_all_nth gget_def split: if_splits)
lemma Forall2_update:
  "list_all2 P xs ys \<Longrightarrow> i < length ys \<Longrightarrow>
   (\<And>b. gget ys i = Some b \<Longrightarrow> P a b) \<Longrightarrow> list_all2 P (xs[i := a]) ys"
  by (auto simp: list_all2_conv_all_nth gget_def nth_list_update)

end
