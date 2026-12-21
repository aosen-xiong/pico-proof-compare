-- Frozen public contracts for the benchmarked revision. Check separately from timing.
module Public where

open import Pico
open REnv
open Ty

private
  variable
    t : CT
    s z : SEnv
    m : Scope
    r r′ r″ : REnv
    h h′ h″ : Heap
    st : Stmt
    e : Expr
    v w : Value
    a : Ty
    q : QR
    l : Method
    i j c d x y f n index rootLoc : Nat
    xs : List Nat
    initial vs ws : List Value

-- AbstractStatePreservation.shallow_abstract_immutability
check-shallow-abstract-immutability : get h i ≡ just (obj (rt immR c) vs) → Config t s r h → StmtType t s m st z →
  Eval t r h st ok r′ h′ → Guard t c f m → Unchanged h′ i (rt immR c) vs f
check-shallow-abstract-immutability arg = Pico.shallow-abstract-immutability arg

-- AbstractStatePreservation.reachable_abs_from_imm_points_to_imm
check-reachable-abs-from-imm-points-to-imm : Config t s r h → get h i ≡ just (obj (rt immR c) vs) →
  Absolute t h i j → ImmAt h j
check-reachable-abs-from-imm-points-to-imm arg = Pico.reachable-abs-from-imm-points-to-imm arg

-- AbstractStatePreservation.abstract_state_preservation
check-abstract-state-preservation : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → Protected t c f → Unchanged h′ i (rt q c) vs f
check-abstract-state-preservation arg = Pico.abstract-state-preservation arg

-- Bigstep.eval_expr_deterministic
check-eval-expr-deterministic : ∀ {p q} → EvalExpr t r h e v p r′ h′ → EvalExpr t r h e w q r″ h″ →
  (v ≡ w) × (p ≡ q) × (r′ ≡ r″) × (h′ ≡ h″)
check-eval-expr-deterministic arg = Pico.eval-expr-deterministic arg

-- Bigstep.eval_stmt_deterministic
check-eval-stmt-deterministic : ∀ {p q} → Eval t r h st p r′ h′ → Eval t r h st q r″ h″ →
  (p ≡ q) × (r′ ≡ r″) × (h′ ≡ h″)
check-eval-stmt-deterministic arg = Pico.eval-stmt-deterministic arg

-- ConcreteState.concrete_assignability_field_write_requires_mutable_receiver
check-concrete-assignability-field-write-requires-mutable-receiver : Strict m → StmtType t s m (write x f y) z →
  Σ Ty λ a → (get s x ≡ just a) × (qual a ≡ mut)
check-concrete-assignability-field-write-requires-mutable-receiver arg = Pico.concrete-assignability-field-write-requires-mutable-receiver arg

-- ConcreteStatePreservation.concrete_state_preservation
check-concrete-state-preservation : get h rootLoc ≡ just (obj (rt immR d) initial) → Absolute t h rootLoc i →
  Config t s r h → StmtType t s concreteS st z → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → Unchanged h′ i (rt q c) vs f
check-concrete-state-preservation arg = Pico.concrete-state-preservation arg

-- ExecutionConfinement.eval_preserves_old_unreachable_object
check-eval-preserves-old-unreachable-object : Config t s r h → Eval t r h st ok r′ h′ →
  get h i ≡ just (obj (rt q c) vs) → get h′ i ≡ just (obj (rt q c) ws) → (FromEnv h r i → Empty) → vs ≡ ws
check-eval-preserves-old-unreachable-object arg = Pico.eval-preserves-old-unreachable-object arg

-- Preservation.preservation_pico
check-preservation-pico : Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Config t z r′ h′
check-preservation-pico arg = Pico.preservation-pico arg

-- Properties.preservation_local_ok
check-preservation-local-ok : Config t s r h → StmtType t s m (local a x) z → Eval t r h (local a x) ok r′ h′ → Config t z r′ h′
check-preservation-local-ok arg = Pico.preservation-local-ok arg

-- Properties.preservation_varass_ok
check-preservation-varass-ok : Config t s r h → StmtType t s m (assign x e) z → Eval t r h (assign x e) ok r′ h′ → Config t z r′ h′
check-preservation-varass-ok arg = Pico.preservation-varass-ok arg

-- Properties.preservation_fldwrite_ok
check-preservation-fldwrite-ok : Config t s r h → StmtType t s m (write x f y) z →
  Eval t r h (write x f y) ok r h′ → Config t z r h′
check-preservation-fldwrite-ok arg = Pico.preservation-fldwrite-ok arg

-- Properties.preservation_new_ok
check-preservation-new-ok : ∀ {b} → Config t s r h → StmtType t s m (new x b c xs) z →
  Eval t r h (new x b c xs) ok r′ h′ → Config t z r′ h′
check-preservation-new-ok arg = Pico.preservation-new-ok arg

-- Reachability.reachable_dec
check-reachable-dec : (h : Heap) (i j : Loc) → Dec (Reach h i j)
check-reachable-dec arg = Pico.reachable-dec arg

-- ReadonlyStatePreservation.readonly_field_write_preservation
check-readonly-field-write-preservation : st ≡ write x index y → get s x ≡ just a → qual a ≡ ro →
  Config t s r h → StmtType t s m st z → Readonly m → Eval t r h st ok r′ h′ →
  get (vars r) x ≡ just (ref i) → get h i ≡ just (obj (rt q c) vs) → Protected t c f → Unchanged h′ i (rt q c) vs f
check-readonly-field-write-preservation arg = Pico.readonly-field-write-preservation arg

-- ReadonlyStatePreservation.readonly_state_preservation
check-readonly-state-preservation : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s m st z → Eval t r h st ok r′ h′ → Readonly m →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  Protected t c f → Unchanged h′ j (rt q c) ws f
check-readonly-state-preservation arg = Pico.readonly-state-preservation arg

-- TransitiveStatePreservation.transitive_state_preservation
check-transitive-state-preservation : st ≡ call x n y xs → get s y ≡ just a → Find t (cls a) n l →
  Config t s r h → StmtType t s transitiveS st z → Eval t r h st ok r′ h′ →
  get (vars r) y ≡ just (ref i) → runtime-lookup-list r xs ≡ just vs →
  FromValues h (ref i ∷ vs) j → get h j ≡ just (obj (rt q c) ws) →
  Unchanged h′ j (rt q c) ws f
check-transitive-state-preservation arg = Pico.transitive-state-preservation arg

-- WFNOMutationEXP.well_typed_no_mutation_exp
check-well-typed-no-mutation-exp : Config t s r h → StmtType t s m st z → Eval t r h st mutation r′ h′ → Empty
check-well-typed-no-mutation-exp arg = Pico.well-typed-no-mutation-exp arg

-- Exercise both typing and evaluation from a concrete well-formed input.
open import StaticExamples using (table)
open import DynamicExamples using (witnessHeap; witness-runtime-configuration-well-formed)

allocation : Stmt
allocation = seq (local (ty ro 0) 1) (new 1 immC 0 [])

audit-start : SEnv
audit-start = ty rdm 0 ∷ []

audit-finish : SEnv
audit-finish = ty rdm 0 ∷ ty ro 0 ∷ []

typed-allocation : StmtType table audit-start readonlyS allocation audit-finish
typed-allocation = tSeq wf (tLocal wf local-ok refl refl)
  (tNew {a = ty ro 0} {as = []} {r = ty rdm 0} {h = ctorSig rdmC []}
    (first , cons fst-wf (cons local-ok nil))
    refl refl refl refl (λ ()) refl nil (direct first first read (identity first)))
  where
    wf = Config.staticOK witness-runtime-configuration-well-formed
    fst-wf : WFType table (ty rdm 0)
    fst-wf = Forall-nth-error 0 (snd wf) refl
    local-ok : WFType table (ty ro 0)
    local-ok = rdmC , refl , read , first

audit-post : Heap
audit-post = obj (rt mutR 0) [] ∷ obj (rt immR 0) [] ∷ []

run-allocation : Eval table (env (ref 0 ∷ [])) witnessHeap allocation ok (env (ref 0 ∷ ref 1 ∷ [])) audit-post
run-allocation = seqS (localS refl) (newS refl refl refl)

checked-audit-post : Config table audit-finish (env (ref 0 ∷ ref 1 ∷ [])) audit-post
checked-audit-post = check-preservation-pico witness-runtime-configuration-well-formed typed-allocation run-allocation
