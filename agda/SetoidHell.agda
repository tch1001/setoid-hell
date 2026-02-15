module SetoidHell where

open import Data.Nat using (ℕ; _+_; zero; suc)
open import Data.Nat.Properties using (+-comm; +-assoc; +-cancelˡ-≡)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary using (IsEquivalence; Setoid)
open import Relation.Binary.PropositionalEquality as ≡
  using (_≡_; refl; sym; trans; cong)

-- Integers as (pos , neg) pairs: (a , b) represents a - b
MyInt : Set
MyInt = ℕ × ℕ

-- Equivalence: (a₁,b₁) ~ (a₂,b₂) iff a₁ + b₂ ≡ a₂ + b₁
_≈_ : MyInt → MyInt → Set
(a₁ , b₁) ≈ (a₂ , b₂) = (a₁ + b₂) ≡ (a₂ + b₁)

-- Reflexivity: a + b ≡ a + b
≈-refl : ∀ {x} → x ≈ x
≈-refl = refl

-- Symmetry
≈-sym : ∀ {x y} → x ≈ y → y ≈ x
≈-sym p = sym p

-- Transitivity (THIS is setoid hell — 20 lines of equational reasoning)
≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {a₁ , b₁} {a₂ , b₂} {a₃ , b₃} p q =
  +-cancelˡ-≡ a₂ (a₁ + b₃) (a₃ + b₁) lemma
  where
    -- We need: a₁ + b₃ ≡ a₃ + b₁
    -- From p: a₁ + b₂ ≡ a₂ + b₁
    -- From q: a₂ + b₃ ≡ a₃ + b₂
    -- Strategy: show a₂ + (a₁ + b₃) ≡ a₂ + (a₃ + b₁)
    lemma : a₂ + (a₁ + b₃) ≡ a₂ + (a₃ + b₁)
    lemma =
      let open ≡.≡-Reasoning in
      begin
        a₂ + (a₁ + b₃)
      ≡⟨ sym (+-assoc a₂ a₁ b₃) ⟩
        (a₂ + a₁) + b₃
      ≡⟨ cong (_+ b₃) (+-comm a₂ a₁) ⟩
        (a₁ + a₂) + b₃
      ≡⟨ +-assoc a₁ a₂ b₃ ⟩
        a₁ + (a₂ + b₃)
      ≡⟨ cong (a₁ +_) q ⟩
        a₁ + (a₃ + b₂)
      ≡⟨ sym (+-assoc a₁ a₃ b₂) ⟩
        (a₁ + a₃) + b₂
      ≡⟨ cong (_+ b₂) (+-comm a₁ a₃) ⟩
        (a₃ + a₁) + b₂
      ≡⟨ +-assoc a₃ a₁ b₂ ⟩
        a₃ + (a₁ + b₂)
      ≡⟨ cong (a₃ +_) p ⟩
        a₃ + (a₂ + b₁)
      ≡⟨ sym (+-assoc a₃ a₂ b₁) ⟩
        (a₃ + a₂) + b₁
      ≡⟨ cong (_+ b₁) (+-comm a₃ a₂) ⟩
        (a₂ + a₃) + b₁
      ≡⟨ +-assoc a₂ a₃ b₁ ⟩
        a₂ + (a₃ + b₁)
      ∎

≈-isEquiv : IsEquivalence _≈_
≈-isEquiv = record
  { refl  = λ {x} → ≈-refl {x}
  ; sym   = λ {x} {y} → ≈-sym {x} {y}
  ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z}
  }

MyInt-setoid : Setoid _ _
MyInt-setoid = record
  { Carrier       = MyInt
  ; _≈_           = _≈_
  ; isEquivalence = ≈-isEquiv
  }

-- Negation: swap components
myint-neg : MyInt → MyInt
myint-neg (a , b) = (b , a)

-- Negation respects equivalence — more manual equational reasoning
neg-cong : ∀ {x y} → x ≈ y → myint-neg x ≈ myint-neg y
neg-cong {a₁ , b₁} {a₂ , b₂} p =
  -- We have p : a₁ + b₂ ≡ a₂ + b₁
  -- We need : b₁ + a₂ ≡ b₂ + a₁
  let open ≡.≡-Reasoning in
  begin
    b₁ + a₂
  ≡⟨ +-comm b₁ a₂ ⟩
    a₂ + b₁
  ≡⟨ sym p ⟩
    a₁ + b₂
  ≡⟨ +-comm a₁ b₂ ⟩
    b₂ + a₁
  ∎

-- Addition
myint-add : MyInt → MyInt → MyInt
myint-add (a₁ , b₁) (a₂ , b₂) = (a₁ + a₂ , b₁ + b₂)

-- Addition respects equivalence (BOTH arguments — double the pain)
add-cong : ∀ {x₁ x₂ y₁ y₂} → x₁ ≈ x₂ → y₁ ≈ y₂ →
           myint-add x₁ y₁ ≈ myint-add x₂ y₂
add-cong {a₁ , b₁} {a₂ , b₂} {c₁ , d₁} {c₂ , d₂} p q =
  -- p : a₁ + b₂ ≡ a₂ + b₁
  -- q : c₁ + d₂ ≡ c₂ + d₁
  -- Need: (a₁ + c₁) + (b₂ + d₂) ≡ (a₂ + c₂) + (b₁ + d₁)
  let open ≡.≡-Reasoning in
  begin
    (a₁ + c₁) + (b₂ + d₂)
  ≡⟨ +-assoc a₁ c₁ (b₂ + d₂) ⟩
    a₁ + (c₁ + (b₂ + d₂))
  ≡⟨ cong (a₁ +_) (sym (+-assoc c₁ b₂ d₂)) ⟩
    a₁ + ((c₁ + b₂) + d₂)
  ≡⟨ cong (a₁ +_) (cong (_+ d₂) (+-comm c₁ b₂)) ⟩
    a₁ + ((b₂ + c₁) + d₂)
  ≡⟨ cong (a₁ +_) (+-assoc b₂ c₁ d₂) ⟩
    a₁ + (b₂ + (c₁ + d₂))
  ≡⟨ cong (a₁ +_) (cong (b₂ +_) q) ⟩
    a₁ + (b₂ + (c₂ + d₁))
  ≡⟨ sym (+-assoc a₁ b₂ (c₂ + d₁)) ⟩
    (a₁ + b₂) + (c₂ + d₁)
  ≡⟨ cong (_+ (c₂ + d₁)) p ⟩
    (a₂ + b₁) + (c₂ + d₁)
  ≡⟨ +-assoc a₂ b₁ (c₂ + d₁) ⟩
    a₂ + (b₁ + (c₂ + d₁))
  ≡⟨ cong (a₂ +_) (sym (+-assoc b₁ c₂ d₁)) ⟩
    a₂ + ((b₁ + c₂) + d₁)
  ≡⟨ cong (a₂ +_) (cong (_+ d₁) (+-comm b₁ c₂)) ⟩
    a₂ + ((c₂ + b₁) + d₁)
  ≡⟨ cong (a₂ +_) (+-assoc c₂ b₁ d₁) ⟩
    a₂ + (c₂ + (b₁ + d₁))
  ≡⟨ sym (+-assoc a₂ c₂ (b₁ + d₁)) ⟩
    (a₂ + c₂) + (b₁ + d₁)
  ∎
