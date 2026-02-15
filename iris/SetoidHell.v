(** * Setoid Hell in Iris: OFE-based approach
    
    Iris doesn't use setoids directly — it uses Ordered Families of 
    Equivalences (OFEs), which are a step-indexed generalization.
    
    An OFE has:
    - A type A
    - A family of equivalence relations ≡{n}≡ for each step index n
    - Monotonicity: x ≡{n+1}≡ y → x ≡{n}≡ y
    - Limit: (∀ n, x ≡{n}≡ y) → x ≡ y
    
    Functions between OFEs must be "non-expansive":
      f is NonExpansive if x ≡{n}≡ y → f(x) ≡{n}≡ f(y)
    
    This is Iris's version of "Proper" — and you must prove NonExpansive
    for every operation, just like proving Proper in Coq setoids.
    
    === WHAT YOU WOULD NEED ===
    
    1. opam switch create iris-dev ocaml.5.2.0
    2. opam repo add coq-released https://coq.inria.fr/opam/released
    3. opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git
    4. opam install coq-iris
    
    === WHAT THE CODE WOULD LOOK LIKE ===
*)

(** Below is what the Iris version would look like if coq-iris were installed.
    We comment it out since it requires the iris opam packages. *)

(*
From iris.algebra Require Import ofe.

(** Step 1: Define our type *)
Record my_int := MkMyInt { mi_pos : nat; mi_neg : nat }.

(** Step 2: Define the OFE structure.
    For a discrete type (no step-indexing needed), we use a "discrete OFE"
    where x ≡{n}≡ y iff x ≡ y for all n. *)

(** The equivalence *)
Definition my_int_equiv (x y : my_int) : Prop :=
  mi_pos x + mi_neg y = mi_pos y + mi_neg x.

(** For a discrete OFE, the step-indexed version is the same at every step *)
Instance my_int_equiv_instance : Equiv my_int := my_int_equiv.
Instance my_int_dist : Dist my_int := λ _ x y, my_int_equiv x y.

(** Prove it's an OFE *)
Instance my_int_ofe_mixin : OfeMixin my_int.
Proof.
  split.
  - (* limit *) intros x y. split.
    + intros Heq n. apply Heq.
    + intros Hstep. apply (Hstep 0).
  - (* symmetric *) intros n x y. unfold dist, my_int_dist, my_int_equiv. lia.
  - (* step down *) intros n x y. unfold dist, my_int_dist. auto.
Qed.

Canonical Structure my_intO : ofe := Ofe my_int my_int_ofe_mixin.

(** Step 3: Define negation and prove it's NonExpansive *)
Definition my_int_neg (x : my_int) : my_int :=
  MkMyInt (mi_neg x) (mi_pos x).

(** This is the Iris equivalent of Proper — every function must be NonExpansive *)
Instance my_int_neg_ne : NonExpansive my_int_neg.
Proof.
  intros n x y Hxy.
  unfold dist, my_int_dist, my_int_equiv in *. simpl. lia.
Qed.

(** For addition: *)
Instance my_int_add_ne :
  NonExpansive2 (λ x y, MkMyInt (mi_pos x + mi_pos y) (mi_neg x + mi_neg y)).
Proof.
  intros n x1 x2 Hx y1 y2 Hy.
  unfold dist, my_int_dist, my_int_equiv in *. simpl. lia.
Qed.
*)

(** The above code demonstrates that in Iris, "setoid hell" becomes
    "OFE hell" — you must prove NonExpansive for every function,
    which is the step-indexed analogue of proving Proper for setoids.
    
    The key insight: Iris ADDS a layer (step-indexing) on top of setoids,
    making the obligations strictly more complex, not less. *)
