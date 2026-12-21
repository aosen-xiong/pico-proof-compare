module Refinement where

open import Syntax
open import Subtyping
open import Helpers
open import Lookup
open import Typing
open import ViewpointAdaptation
open MethodSig hiding (name)
open Compatible
open Ty

private
  variable
    t : CT
    x y z : MethodSig
    a b : Ty
    i : Nat
    k : QC
    p q : Q

trans : ∀ {X : Set} {a b c : X} → a ≡ b → b ≡ c → a ≡ c
trans refl e = e

sym : ∀ {X : Set} {a b : X} → a ≡ b → b ≡ a
sym refl = refl

method-signature-refinement-scope-eq : Refines t x y → scope x ≡ scope y
method-signature-refinement-scope-eq identical = refl
method-signature-refinement-scope-eq (step _ _ _ h) = scopes h
method-signature-refinement-scope-eq (compose f g) =
  trans (method-signature-refinement-scope-eq f) (method-signature-refinement-scope-eq g)

arity : ∀ {P : Ty → Ty → Set} {xs ys} → All₂ P xs ys → length ys ≡ length xs
arity nil = refl
arity (cons _ h) = lift suc (arity h)

method-signature-refinement-params-length : Refines t x y → length (params x) ≡ length (params y)
method-signature-refinement-params-length identical = refl
method-signature-refinement-params-length (step _ _ _ h) = arity (args h)
method-signature-refinement-params-length (compose f g) =
  trans (method-signature-refinement-params-length f) (method-signature-refinement-params-length g)

method-signature-refinement-receiver-base : Refines t x y → InDom t (cls (recv x)) →
  Base t (cls (recv x)) (cls (recv y))
method-signature-refinement-receiver-base identical = identity
method-signature-refinement-receiver-base (step _ b _ _) _ = b
method-signature-refinement-receiver-base (compose f g) d =
  let r = method-signature-refinement-receiver-base f d in
  chain r (method-signature-refinement-receiver-base g (snd (base_subtype_domain r)))

-- A single override adapts the parent's qualifier in the child's bound.
view : QC → Q → Q
view k p = vpa-mutability-qq-abstract-state (classQ k) p

MutRO RB MB IB RdmRO Concrete : Q → Set
MutRO p = (p ≡ mut) ⊎ (p ≡ ro)
RB p = (p ≡ rdm) ⊎ (p ≡ bot)
MB p = (p ≡ mut) ⊎ (p ≡ bot)
IB p = (p ≡ imm) ⊎ (p ≡ bot)
RdmRO p = (p ≡ rdm) ⊎ (p ≡ ro)
Concrete p = MB p ⊎ (IB p ⊎ RB p)

R S : MethodSig → Q
R x = qual (ret x)
S x = qual (recv x)

view-ro : ∀ k → view k ro ≡ ro
view-ro mutC = refl
view-ro immC = refl
view-ro rdmC = refl

view-mut : ∀ k → view k mut ≡ mut
view-mut mutC = refl
view-mut immC = refl
view-mut rdmC = refl

ro-up : ro ⊑ q → q ≡ ro
ro-up (same _) = refl
ro-up read = refl

mut-up : mut ⊑ q → MutRO q
mut-up (same _) = left refl
mut-up read = right refl

method-signature-refinement-ro-receiver : Refines t x y → S y ≡ ro → S x ≡ ro
method-signature-refinement-ro-receiver identical e = e
method-signature-refinement-ro-receiver (step {b = k} _ _ _ h) e with receiver h
... | r rewrite e | view-ro k = ro-up r
method-signature-refinement-ro-receiver (compose f g) e =
  method-signature-refinement-ro-receiver f (method-signature-refinement-ro-receiver g e)

method-signature-refinement-mut-receiver : Refines t x y → S y ≡ mut → MutRO (S x)
method-signature-refinement-mut-receiver identical e = left e
method-signature-refinement-mut-receiver (step {b = k} _ _ _ h) e with receiver h
... | r rewrite e | view-mut k = mut-up r
method-signature-refinement-mut-receiver (compose f g) e with method-signature-refinement-mut-receiver g e
... | left m = method-signature-refinement-mut-receiver f m
... | right r = right (method-signature-refinement-ro-receiver f r)

rb-down : p ⊑ q → RB q → RB p
rb-down (same _) h = h
rb-down read (left ())
rb-down read (right ())
rb-down bottom h = right refl

unview : ∀ k p → RB (view k p) → RB p
unview mutC mut (left ())
unview immC mut (left ())
unview rdmC mut (left ())
unview mutC mut (right ())
unview immC mut (right ())
unview rdmC mut (right ())
unview mutC imm (left ())
unview immC imm (left ())
unview rdmC imm (left ())
unview mutC imm (right ())
unview immC imm (right ())
unview rdmC imm (right ())
unview mutC ro (left ())
unview immC ro (left ())
unview rdmC ro (left ())
unview mutC ro (right ())
unview immC ro (right ())
unview rdmC ro (right ())
unview mutC lost (left ())
unview immC lost (left ())
unview rdmC lost (left ())
unview mutC lost (right ())
unview immC lost (right ())
unview rdmC lost (right ())
unview k rdm _ = left refl
unview k bot _ = right refl

unbot : ∀ k p → view k p ≡ bot → p ≡ bot
unbot mutC rdm ()
unbot immC rdm ()
unbot rdmC rdm ()
unbot k bot _ = refl
unbot mutC mut ()
unbot mutC imm ()
unbot mutC ro ()
unbot mutC lost ()
unbot immC mut ()
unbot immC imm ()
unbot immC ro ()
unbot immC lost ()
unbot rdmC mut ()
unbot rdmC imm ()
unbot rdmC ro ()
unbot rdmC lost ()


bot-down : p ⊑ q → q ≡ bot → p ≡ bot
bot-down (same _) e = e
bot-down bottom _ = refl

override-qualifier-rdm-or-bot-backwards : ∀ k p → view k p ⊑ q → RB q → RB p
override-qualifier-rdm-or-bot-backwards k p r h = unview k p (rb-down r h)

override-parameter-rdm-or-bot-backwards : ∀ k → Qualified t (adapt k a) b → RB (qual b) → RB (qual a)
override-parameter-rdm-or-bot-backwards {a = a} k r =
  override-qualifier-rdm-or-bot-backwards k (qual a) (qualified_type_subtype_q_subtype r)

override-parameter-bot-backwards : ∀ k → Qualified t (adapt k a) b → qual b ≡ bot → qual a ≡ bot
override-parameter-bot-backwards {a = a} k r e = unbot k (qual a) (bot-down (qualified_type_subtype_q_subtype r) e)

method-signature-refinement-receiver-rdm-or-bot : Refines t x y → RB (S x) → RB (S y)
method-signature-refinement-receiver-rdm-or-bot identical h = h
method-signature-refinement-receiver-rdm-or-bot (step {y = y} {b = k} _ _ _ w) h =
  override-qualifier-rdm-or-bot-backwards k (S y) (receiver w) h
method-signature-refinement-receiver-rdm-or-bot (compose f g) h =
  method-signature-refinement-receiver-rdm-or-bot g (method-signature-refinement-receiver-rdm-or-bot f h)



middle : ∀ {xs ys : SEnv} → length xs ≡ length ys → get xs i ≡ just a →
  Σ Ty λ b → get ys i ≡ just b
middle {i = zero} {xs = _ ∷ _} {ys = _ ∷ _} _ e = _ , refl
middle {i = suc i} {xs = _ ∷ xs} {ys = _ ∷ ys} eq e =
  middle {i = i} {xs = xs} {ys = ys} (pred-eq eq) e
  where
    pred-eq : ∀ {m n} → suc m ≡ suc n → m ≡ n
    pred-eq refl = refl

-- Carry an invariant relating a parameter to the result of the same method.
transport-param : (P : Q → Q → Set) →
  (∀ k {p q r s} → view k p ⊑ q → r ⊑ view k s → P q r → P p s) →
  Refines t x y → get (params x) i ≡ just a → get (params y) i ≡ just b →
  P (qual a) (R x) → P (qual b) (R y)
transport-param P move identical e f h rewrite unique e f = h
transport-param {y = y} {i = i} {a = a} {b = b} P move (step {b = k} _ _ _ w) e f h =
  move k {qual b} {qual a} {s = R y}
    (qualified_type_subtype_q_subtype (Forall2-nth-error i (args w) f e))
    (qualified_type_subtype_q_subtype (returns w)) h
transport-param {x = x} {i = i} P move (compose {y = y} f g) e r h
  with middle {i = i} {xs = params x} {ys = params y} (method-signature-refinement-params-length f) e
... | z , m = transport-param {i = i} P move g m r (transport-param {i = i} P move f e m h)

method-signature-refinement-parameter-rdm-or-bot : Refines t x y →
  get (params x) i ≡ just a → get (params y) i ≡ just b → RB (qual a) → RB (qual b)
method-signature-refinement-parameter-rdm-or-bot {i = i} =
  transport-param {i = i} (λ q _ → RB q) (λ k {p} r _ → override-qualifier-rdm-or-bot-backwards k p r)

method-signature-refinement-parameter-bot-backwards : Refines t x y →
  get (params x) i ≡ just a → get (params y) i ≡ just b → qual a ≡ bot → qual b ≡ bot
method-signature-refinement-parameter-bot-backwards {i = i} =
  transport-param {i = i} (λ q _ → q ≡ bot) (λ k {p} r _ e → unbot k p (bot-down r e))

subtype-mut-or-bot : Qualified t a b → qual b ≡ mut → MB (qual a)
subtype-mut-or-bot r e with qualified_type_subtype_q_subtype r
... | same _ = left e
... | bottom = right refl
... | read with e
...   | ()

down : p ⊑ q → Concrete q → Concrete p
down (same _) h = h
down bottom _ = left (right refl)
down read (left (left ()))
down read (left (right ()))
down read (right (left (left ())))
down read (right (left (right ())))
down read (right (right (left ())))
down read (right (right (right ())))

subtype-concrete-or-rdm-or-bot : Qualified t a b → Concrete (qual b) → Concrete (qual a)
subtype-concrete-or-rdm-or-bot r = down (qualified_type_subtype_q_subtype r)

adapt-concrete : ∀ k p → Concrete p → Concrete (view k p)
adapt-concrete mutC mut h = h
adapt-concrete mutC imm h = h
adapt-concrete mutC bot h = h
adapt-concrete mutC rdm h = left (left refl)
adapt-concrete immC mut h = h
adapt-concrete immC imm h = h
adapt-concrete immC bot h = h
adapt-concrete immC rdm h = right (left (left refl))
adapt-concrete rdmC mut h = h
adapt-concrete rdmC imm h = h
adapt-concrete rdmC bot h = h
adapt-concrete rdmC rdm h = h
adapt-concrete _ ro (left (left ()))
adapt-concrete _ ro (left (right ()))
adapt-concrete _ ro (right (left (left ())))
adapt-concrete _ ro (right (left (right ())))
adapt-concrete _ ro (right (right (left ())))
adapt-concrete _ ro (right (right (right ())))
adapt-concrete _ lost (left (left ()))
adapt-concrete _ lost (left (right ()))
adapt-concrete _ lost (right (left (left ())))
adapt-concrete _ lost (right (left (right ())))
adapt-concrete _ lost (right (right (left ())))
adapt-concrete _ lost (right (right (right ())))

override-return-concrete-or-rdm-or-bot : ∀ k q → p ⊑ view k q → Concrete q → Concrete p
override-return-concrete-or-rdm-or-bot k q r h = down r (adapt-concrete k q h)

transport-result : (P : Q → Set) → (∀ k p q → p ⊑ view k q → P q → P p) →
  Refines t x y → P (R y) → P (R x)
transport-result P move identical h = h
transport-result {x = x} {y} P move (step {b = k} _ _ _ w) h =
  move k (R x) (R y) (qualified_type_subtype_q_subtype (returns w)) h
transport-result P move (compose f g) h = transport-result P move f (transport-result P move g h)

method-signature-refinement-return-concrete-or-rdm-or-bot : Refines t x y → Concrete (R y) → Concrete (R x)
method-signature-refinement-return-concrete-or-rdm-or-bot =
  transport-result Concrete (λ k _ q → override-return-concrete-or-rdm-or-bot k q)

override-return-bot : ∀ k → p ⊑ view k bot → p ≡ bot
override-return-bot mutC r = bot-down r refl
override-return-bot immC r = bot-down r refl
override-return-bot rdmC r = bot-down r refl

method-signature-refinement-return-bot : Refines t x y → R y ≡ bot → R x ≡ bot
method-signature-refinement-return-bot = transport-result (_≡ bot) λ { k p .bot r refl → override-return-bot k r }

mut-down : p ⊑ mut → MB p
mut-down (same _) = left refl
mut-down bottom = right refl

imm-down : p ⊑ imm → IB p
imm-down (same _) = left refl
imm-down bottom = right refl

override-return-mut-or-bot : ∀ k → p ⊑ view k mut → MB p
override-return-mut-or-bot k r rewrite view-mut k = mut-down r

method-signature-refinement-return-mut-or-bot : Refines t x y → R y ≡ mut → MB (R x)
method-signature-refinement-return-mut-or-bot r e = transport-result MB move r (left e)
  where
    move : ∀ k p q → p ⊑ view k q → MB q → MB p
    move k p .mut s (left refl) = override-return-mut-or-bot k s
    move k p .bot s (right refl) = right (override-return-bot k s)

method-signature-refinement-return-imm-or-bot : Refines t x y → R y ≡ imm → IB (R x)
method-signature-refinement-return-imm-or-bot r e = transport-result IB move r (left e)
  where
    move : ∀ k p q → p ⊑ view k q → IB q → IB p
    move mutC p .imm s (left refl) = imm-down s
    move immC p .imm s (left refl) = imm-down s
    move rdmC p .imm s (left refl) = imm-down s
    move k p .bot s (right refl) = right (override-return-bot k s)


-- With RDM on both sides of a parameter, only an RDM class bound can
-- transport that parameter. In that case a return in RB stays in RB.
fixed-bound : ∀ k → view k rdm ⊑ rdm → k ≡ rdmC
fixed-bound mutC ()
fixed-bound immC ()
fixed-bound rdmC _ = refl

Trace : Q → Q → Set
Trace q r = (q ≡ bot) ⊎ ((q ≡ rdm) × (RB r → Empty))

trace-step : ∀ k {p q r s} → view k p ⊑ q → r ⊑ view k s → Trace q r → Trace p s
trace-step k {p} arg ret' (left e) = left (unbot k p (bot-down arg e))
trace-step k {p} arg ret' (right (refl , n)) with override-qualifier-rdm-or-bot-backwards k p arg (left refl)
... | right e = left e
... | left refl with fixed-bound k arg
...   | refl = right (refl , λ h → n (rb-down ret' (preserved h)))
  where
    preserved : ∀ {s} → RB s → RB (view rdmC s)
    preserved (left refl) = left refl
    preserved (right refl) = right refl

start : p ≡ mut → Trace rdm p
start refl = right (refl , λ { (left ()) ; (right ()) })

finish : Trace p q → q ≡ rdm → p ≡ bot
finish (left e) _ = e
finish (right (_ , n)) e = elim (n (left e))

override-rdm-return-to-mut-rdm-parameter-requires-parent-bot : ∀ k {u v} →
  Qualified t a (adapt k b) → qual b ≡ rdm → qual a ≡ mut →
  Qualified t (adapt k v) u → qual u ≡ rdm → qual v ≡ bot
override-rdm-return-to-mut-rdm-parameter-requires-parent-bot {a = a} {b} k {u} {v} r s e arg eu =
  finish (trace-step k {qual v} {qual u} {qual a} {qual b}
    (qualified_type_subtype_q_subtype arg) (qualified_type_subtype_q_subtype r)
    (right (eu , λ h → reject e h))) s
  where
    reject : ∀ {p} → p ≡ mut → RB p → Empty
    reject refl (left ())
    reject refl (right ())

method-signature-refinement-mut-return-rdm-parameter-parent-bot : Refines t x y →
  R y ≡ rdm → R x ≡ mut → get (params x) i ≡ just a → get (params y) i ≡ just b →
  qual a ≡ rdm → qual b ≡ bot
method-signature-refinement-mut-return-rdm-parameter-parent-bot {i = i} r s e g h a =
  finish (transport-param {i = i} Trace trace-step r g h (initial a e)) s
  where
    initial : ∀ {p q} → p ≡ rdm → q ≡ mut → Trace p q
    initial refl = start

-- The paired invariant retains the relation between the return and receiver
-- at intermediate signatures, even when the result becomes immutable or Bot.
data Shape : Q → Q → Set where
  flexible : ∀ {q} → RdmRO q → Shape rdm q
  mutable : ∀ {q} → MutRO q → Shape mut q
  frozen : ∀ {q} → Shape imm q
  low : ∀ {q} → Shape bot q

mut-shape : p ⊑ mut → MutRO q → Shape p q
mut-shape (same _) h = mutable h
mut-shape bottom _ = low

imm-shape : p ⊑ imm → Shape p q
imm-shape (same _) = frozen
imm-shape bottom = low

rdm-shape : p ⊑ rdm → RdmRO q → Shape p q
rdm-shape (same _) h = flexible h
rdm-shape bottom _ = low

rdm-up : rdm ⊑ q → RdmRO q
rdm-up (same _) = left refl
rdm-up read = right refl

shape-step : ∀ k {a b c d} → a ⊑ view k c → view k d ⊑ b → Shape c d → Shape a b
shape-step k r s low rewrite override-return-bot k r = low
shape-step mutC r s frozen = imm-shape r
shape-step immC r s frozen = imm-shape r
shape-step rdmC r s frozen = imm-shape r
shape-step k r s (mutable (left refl)) rewrite view-mut k = mut-shape r (mut-up s)
shape-step k r s (mutable (right refl)) rewrite view-mut k | view-ro k = mut-shape r (right (ro-up s))
shape-step mutC r s (flexible (left refl)) = mut-shape r (mut-up s)
shape-step mutC r s (flexible (right refl)) = mut-shape r (right (ro-up s))
shape-step immC r s (flexible _) = imm-shape r
shape-step rdmC r s (flexible (left refl)) = rdm-shape r (rdm-up s)
shape-step rdmC r s (flexible (right refl)) = rdm-shape r (right (ro-up s))

shapes : Refines t x y → Shape (R y) (S y) → Shape (R x) (S x)
shapes identical h = h
shapes {y = y} (step {b = k} _ _ _ w) h =
  shape-step k {c = R y} {d = S y} (qualified_type_subtype_q_subtype (returns w)) (receiver w) h
shapes (compose f g) h = shapes f (shapes g h)

method-signature-refinement-from-rdm-receiver-shape : Refines t x y → R y ≡ rdm → RdmRO (S y) →
  (R x ≡ mut → MutRO (S x)) × (R x ≡ rdm → RdmRO (S x))
method-signature-refinement-from-rdm-receiver-shape r e h = project (shapes r (initial e h))
  where
    initial : ∀ {a b} → a ≡ rdm → RdmRO b → Shape a b
    initial refl = flexible
    project : ∀ {a b} → Shape a b → (a ≡ mut → MutRO b) × (a ≡ rdm → RdmRO b)
    project (flexible p) = (λ ()) , (λ _ → p)
    project (mutable p) = (λ _ → p) , (λ ())
    project frozen = (λ ()) , (λ ())
    project low = (λ ()) , (λ ())

method-signature-refinement-mut-from-rdm-has-ro-receiver : Refines t x y → SafeRoots x →
  R y ≡ rdm → RdmRO (S y) → R x ≡ mut → S x ≡ ro
method-signature-refinement-mut-from-rdm-has-ro-receiver r (safe , _) e h m
  with fst (method-signature-refinement-from-rdm-receiver-shape r e h) m
... | right p = p
... | left p = elim (impossible safe p)
  where
    impossible : ∀ {q} → Nonmutable q → q ≡ mut → Empty
    impossible () refl
