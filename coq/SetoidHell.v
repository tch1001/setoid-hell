From Stdlib Require Import Setoid Morphisms Lia.
From Stdlib.Classes Require Import SetoidClass.

(** * Integers as pairs of naturals: "Setoid Hell" demo *)

(** (a, b) represents the integer a - b *)
Record MyInt := mkMyInt { pos : nat ; neg : nat }.

Definition myint_eq (x y : MyInt) : Prop :=
  pos x + neg y = pos y + neg x.

Lemma myint_eq_refl : forall x, myint_eq x x.
Proof. unfold myint_eq; lia. Qed.

Lemma myint_eq_sym : forall x y, myint_eq x y -> myint_eq y x.
Proof. unfold myint_eq; lia. Qed.

Lemma myint_eq_trans : forall x y z,
  myint_eq x y -> myint_eq y z -> myint_eq x z.
Proof. unfold myint_eq; lia. Qed.

#[export] Instance myint_equiv : Equivalence myint_eq :=
  { Equivalence_Reflexive := myint_eq_refl
  ; Equivalence_Symmetric := myint_eq_sym
  ; Equivalence_Transitive := myint_eq_trans }.

#[export] Instance myint_setoid : Setoid MyInt :=
  { equiv := myint_eq }.

(** Negation: swap the components *)
Definition myint_neg (x : MyInt) : MyInt :=
  mkMyInt (neg x) (pos x).

(** Negation respects the equivalence *)
#[export] Instance myint_neg_proper : Proper (myint_eq ==> myint_eq) myint_neg.
Proof. unfold Proper, respectful, myint_eq, myint_neg; simpl; lia. Qed.

(** Addition *)
Definition myint_add (x y : MyInt) : MyInt :=
  mkMyInt (pos x + pos y) (neg x + neg y).

(** Addition respects the equivalence (binary Proper instance) *)
#[export] Instance myint_add_proper :
  Proper (myint_eq ==> myint_eq ==> myint_eq) myint_add.
Proof. unfold Proper, respectful, myint_eq, myint_add; simpl; lia. Qed.

(** Now we can rewrite under neg and add: *)
Example test : forall a b,
  myint_eq a b -> myint_eq (myint_neg a) (myint_neg b).
Proof.
  intros a b Hab.
  (* setoid_rewrite works thanks to Proper instances *)
  rewrite Hab. reflexivity.
Qed.

Example test_add : forall a b c d,
  myint_eq a b -> myint_eq c d ->
  myint_eq (myint_add a c) (myint_add b d).
Proof.
  intros a b c d Hab Hcd.
  rewrite Hab, Hcd. reflexivity.
Qed.
