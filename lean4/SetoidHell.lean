/-
  Setoid Hell demo in Lean 4: Integers as (ℕ × ℕ) pairs
  (a, b) represents the integer a - b
  (a₁,b₁) ~ (a₂,b₂) iff a₁ + b₂ = a₂ + b₁
-/

def MyIntRaw := Nat × Nat

def myint_rel (x y : MyIntRaw) : Prop :=
  x.1 + y.2 = y.1 + x.2

instance myIntSetoid : Setoid MyIntRaw where
  r := myint_rel
  iseqv := {
    refl := fun x => by unfold myint_rel; omega
    symm := fun h => by unfold myint_rel at *; omega
    trans := fun h1 h2 => by unfold myint_rel at *; omega
  }

-- The quotient type — this IS the integer type
def MyInt := Quotient myIntSetoid

namespace MyInt

def mk (a b : Nat) : MyInt := Quotient.mk myIntSetoid (a, b)

-- Negation: swap components
def neg (x : MyInt) : MyInt :=
  Quotient.lift (fun p : MyIntRaw => Quotient.mk myIntSetoid (p.2, p.1))
    (fun a b (h : myint_rel a b) => by
      apply Quotient.sound
      show myint_rel (a.2, a.1) (b.2, b.1)
      unfold myint_rel at *; omega)
    x

-- Addition
def add (x y : MyInt) : MyInt :=
  Quotient.lift₂ (fun p q : MyIntRaw => Quotient.mk myIntSetoid (p.1 + q.1, p.2 + q.2))
    (fun a₁ b₁ a₂ b₂ (h1 : a₁ ≈ a₂) (h2 : b₁ ≈ b₂) => by
      apply Quotient.sound
      change myint_rel (a₁.1 + b₁.1, a₁.2 + b₁.2) (a₂.1 + b₂.1, a₂.2 + b₂.2)
      unfold myint_rel
      change myint_rel a₁ a₂ at h1
      change myint_rel b₁ b₂ at h2
      unfold myint_rel at h1 h2
      omega)
    x y

-- Proofs work directly on the quotient — no setoid rewriting!
theorem neg_neg (x : MyInt) : neg (neg x) = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    simp [neg]
    apply Quotient.sound
    show myint_rel (a.1, a.2) a
    unfold myint_rel; omega

theorem add_comm (x y : MyInt) : add x y = add y x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      simp [add]
      apply Quotient.sound
      show myint_rel (a.1 + b.1, a.2 + b.2) (b.1 + a.1, b.2 + a.2)
      unfold myint_rel; omega

end MyInt
