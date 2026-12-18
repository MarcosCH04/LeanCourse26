module

public import Mathlib

#click_suggestions

universe u

section algebra_under

def Tietze1' {α : Type*} {X: Set α} (R S : Set (FreeGroup X)) (s : FreeGroup X)
{t : Set (FreeGroup X)} (s_in_NR : s ∈ Subgroup.normalClosure R) (S_eq_Rus : S = R ∪ {s}):=
  have hst : S.MapsTo (MonoidHom.id (FreeGroup X)) (Subgroup.normalClosure R) := by
    unfold Set.MapsTo
    intro x hx
    simp
    rw [S_eq_Rus] at hx
    apply Set.mem_or_mem_of_mem_union at hx
    sorry
  PresentedGroup.map (MonoidHom.id (FreeGroup X)) hst


-- #check Tietze1'

-- #check PresentedGroup.map (MonoidHom.id (FreeGroup X))

def Tietze1'' {α : Type*} {X: Set α} (R : Set (FreeGroup X)) (s : FreeGroup X)
(hs : s ∈ Subgroup.normalClosure R) : (PresentedGroup (R ∪ {s})) ≃* (PresentedGroup R) := by
  apply QuotientGroup.quotientMulEquivOfEq
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x (hx | rfl)
    · exact Subgroup.subset_normalClosure hx
    · exact hs
  · exact Subgroup.normalClosure_mono Set.subset_union_left

def Tietze2'' {α : Type*} {X: Set α} (R : Set (FreeGroup X)) (y : α) (ξ : FreeGroup X) :
(PresentedGroup (R ∪ {y * ξ⁻¹})) ≃* (PresentedGroup R) := by sorry


-- #check QuotientGroup.coe_mk'

-- TODO : Tietzeseq and Tietzethm cleanup

inductive Tietzeseq :
    ℕ → ∀ {α β : Type u}, Set (FreeGroup α) → Set (FreeGroup β) → Prop where
 | refl {α : Type u} (P : Set (FreeGroup α)) :
      Tietzeseq 0 P P
  | T1' {n : ℕ} {α β : Type u} {P R : Set (FreeGroup α)} {Q : Set (FreeGroup β)}
      (h : Tietze1' P R) (rest : Tietzeseq n R Q) :
      Tietzeseq (n + 1) P Q
  | T1'' {n : ℕ} {α β : Type u} {P R : Set (FreeGroup α)} {Q : Set (FreeGroup β)}
      (h : Tietze1'' P R) (rest : Tietzeseq n R Q) :
      Tietzeseq (n + 1) P Q
  | T2' {n : ℕ} {α γ β : Type u} [Finite γ]
      {P : Set (FreeGroup α)} {R : Set (FreeGroup γ)} {Q : Set (FreeGroup β)}
      (h : Tietze2' P R) (rest : Tietzeseq n R Q) :
      Tietzeseq (n + 1) P Q
  | T2'' {n : ℕ} {α γ β : Type u} [Finite γ]
      {P : Set (FreeGroup α)} {R : Set (FreeGroup γ)} {Q : Set (FreeGroup β)}
      (h : Tietze2'' P R) (rest : Tietzeseq n R Q) :
      Tietzeseq (n + 1) P Q

--  | step1 : ∀ {R S : Set (FreeGroup α)} {s : FreeGroup α} (s_in_NR : s ∈ Subgroup.normalClosure R) (S_eq_Rus : S = R ∪ {s}), Tietzeseq α (PresentedGroup R) (PresentedGroup S)
--  | step2 : ∀ {R S : Set (FreeGroup α)} {y : α} {ξ : FreeGroup α}, Tietzeseq α (PresentedGroup R) (PresentedGroup (R ∪ {y * ξ⁻¹}))
--  | symm : ∀ {R S : Set (FreeGroup α)}, Tietzeseq α (PresentedGroup R) (PresentedGroup S) → Tietzeseq α (PresentedGroup S) (PresentedGroup R)
--  | trans : ∀ {R S T : Set (FreeGroup α)}, Tietzeseq α (PresentedGroup R) (PresentedGroup S) → Tietzeseq α (PresentedGroup S) (PresentedGroup T) → Tietzeseq α (PresentedGroup R) (PresentedGroup T)

theorem TietzeTransformation {α} (P Q: PresentedGroup): Nonempty (P.toGroup ≃* Q.toGroup)↔ ∃ N, Tietzeseq ℕ P Q := by
  sorry

end algebra_under

section Derivation_stuff

-- Compare against Derivation struc
-- Technically it is the skew-derivation with σ = 1. Skew-derivations mentioned but not implemented.
structure Derivation' (R G : Type*) [CommRing R] [Group G]
  extends MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G where
    skew_Leibniz (g₁ g₂ : G) : toLinearMap (MonoidAlgebra.single g₁ 1 * MonoidAlgebra.single g₂ 1)
      = toLinearMap (MonoidAlgebra.single g₁ 1) +
        MonoidAlgebra.single g₁ 1 * toLinearMap (MonoidAlgebra.single g₂ 1)

-- Some interesting lemmas (basically showing it is a 1-derivation)
-- TOASK : This seems like a useful lemma to have? Semirings have 1, so it would always apply.
-- TOASK : Maybe we could add @[simp]? Depends on how simp-dependant we want to be.
lemma single_one_mul_eq_one_smul {R G : Type} [Semiring R] [Group G] (f : MonoidAlgebra R G) :
    MonoidAlgebra.single 1 1 * f = 1 • f := by
  ext
  simp only [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul, one_smul]

-- TOASK : Is this not in Mathlib? weird
lemma two_mul_self_eq_self_iff_self_eq_zero {R : Type} [Ring R] {r : R} : 2 * r = r ↔ r = 0 := by
  constructor
  ·intro h
   rwa [two_mul, add_eq_right] at h
  ·intro h
   rw [h, mul_zero]

lemma Derivation'_zero {R G : Type} [CommRing R] [Group G] (D : Derivation' R G) (r : R):
    D.toLinearMap (MonoidAlgebra.single 1 r) = 0 := by
  -- For D(r)=0 it suffices D(1)=0 by linearity
  rw [←mul_one r, ← MonoidAlgebra.smul_single', LinearMap.map_smul]
  apply smul_eq_zero_of_right
  have : D.toLinearMap (MonoidAlgebra.single 1 1) =
         2 * D.toLinearMap (MonoidAlgebra.single 1 1) := by
    -- We apply Leibniz on 1 = 1 * 1 to the lhs.
    nth_rw 1 [←mul_one (1 : G), ← mul_one (1 : R), ← MonoidAlgebra.single_mul_single,
              D.skew_Leibniz]
    -- Simplify and obtain 2 * x = 0 => x = 0.
    nth_rw 1 [single_one_mul_eq_one_smul, one_smul, ← two_mul]
  apply two_mul_self_eq_self_iff_self_eq_zero.mp
  exact this.symm

lemma Derivation'_inv {R G : Type} [CommRing R] [Group G] (D : Derivation' R G) :
    ∀ g : G, D.toLinearMap (MonoidAlgebra.of R G (g⁻¹)) =
    - MonoidAlgebra.of R G (g⁻¹) * D.toLinearMap (MonoidAlgebra.of R G g) := by
  intro g
  -- Use Derivation'_zero over 1 = g⁻¹ * g
  have : 0 = D.toLinearMap (MonoidAlgebra.of R G (g⁻¹)) +
  MonoidAlgebra.of R G (g⁻¹) * D.toLinearMap (MonoidAlgebra.of R G g) := by
    rw [← Derivation'_zero D 1, ← mul_inv_cancel g⁻¹, inv_inv, ← mul_one (1:R),
    ← MonoidAlgebra.single_mul_single, D.skew_Leibniz, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply]
  rw [← zero_add (-(MonoidAlgebra.of R G) g⁻¹ * D.toLinearMap ((MonoidAlgebra.of R G) g)), this]
  simp only [MonoidAlgebra.of_apply, neg_mul, add_neg_cancel_right]

-- TODO : Extend and add rest of props
end Derivation_stuff

section maps_slowly
open MonoidAlgebra Classical FreeGroup

-- We want to define foxderivative, therefore R[FreeGroup X] →ₗ[R] R[FreeGroup X].

-- We can define from just X → R[FreeGroup X] as a Kronecker delta.
noncomputable def elementmap {X R : Type*} [CommRing R] (x : X): X → MonoidAlgebra R (FreeGroup X)
:= Pi.single x (single (of x) 1)

-- TODO : Maybe easier to just consider Pi.single_eq_same
-- Sanity check on Pi
example (n : ℕ): (elementmap n : ℕ → MonoidAlgebra ℤ (FreeGroup ℕ)) n = single (of n) 1 := by
  simp only [elementmap, Pi.single_eq_same]
example (n m : ℕ) (hneq : n ≠ m): (elementmap n : ℕ → MonoidAlgebra ℤ (FreeGroup ℕ)) m = 0 := by
  simp only [elementmap, ne_eq, hneq, not_false_eq_true, Pi.single_eq_of_ne']

-- To extend it to R[FreeGroup X], first extend to lists, since FreeGroup = Lists/Reduction.
noncomputable def listmap {X R : Type*} [CommRing R] (x : X) :
    List (X × Bool) → R[FreeGroup X]
  | [] => 0 -- TODO : Could prove that it makes sense: ∂(1:G) = ∂(1·1) = 2∂1 => ∂1 = 0
  | (y, true) :: w => -- By skew
      elementmap x y +
      single (FreeGroup.of y) 1 * listmap x w
  | (y, false) :: w => -- TODO : Maybe useful to prove identity ∂x⁻¹ = -x⁻¹∂x
      -single (FreeGroup.of y)⁻¹ 1 * elementmap x y +
      single (FreeGroup.of y)⁻¹ 1 * listmap x w

noncomputable def freegroupmap {X R : Type*} [CommRing R] (x : X) :
    FreeGroup X → R[FreeGroup X] := fun f => listmap x f.toWord






lemma listmap_append {X : Type*} (R : Type*) [CommRing R] (x : X) (w₁ w₂ : List (X × Bool)) :
    (listmap x (w₁ ++ w₂) : MonoidAlgebra R (FreeGroup X)) =
      listmap x w₁ + single (FreeGroup.mk w₁) 1 * listmap x w₂ := by
  induction w₁ with
  | nil =>
    simp [listmap]
    rw [show FreeGroup.mk ([] : List (X × Bool)) = 1 from rfl, ← MonoidAlgebra.one_def, one_mul]
  | cons hd tl ih =>
    rcases hd with ⟨y, _ | _⟩
    · have hmk : FreeGroup.mk ((y, false) :: tl) = (FreeGroup.of y)⁻¹ * FreeGroup.mk tl := by
        rw [← List.singleton_append]
        rfl
      simp [listmap, hmk, ih, add_assoc, mul_add, ← mul_assoc, single_mul_single]
    · have hmk : FreeGroup.mk ((y, true) :: tl) = FreeGroup.of y * FreeGroup.mk tl := by
        rw [← List.singleton_append]
        rfl
      simp [listmap, hmk, ih, add_assoc, mul_add, ← mul_assoc, single_mul_single, mul_one]


lemma listmap_of_red {X : Type*} (R : Type*) [CommRing R] (x : X) {w₁ w₂ : List (X × Bool)}
    (h : FreeGroup.Red w₁ w₂) : (listmap x w₁ : MonoidAlgebra R (FreeGroup X)) = listmap x w₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    cases hstep
    simp only [listmap_append]
    congr 1
    cases ‹Bool› <;>
        · simp [listmap, mul_add, ← mul_assoc, single_mul_single, ← MonoidAlgebra.one_def]

lemma listmap_reduce {X : Type*} (R : Type*) [CommRing R] (x : X) (w : List (X × Bool)) :
    (listmap x (FreeGroup.reduce w) : MonoidAlgebra R (FreeGroup X)) = listmap x w :=
  (listmap_of_red R x FreeGroup.reduce.red).symm



noncomputable def foxderivative {X R : Type*} [CommRing R] (x : X) :
    Derivation' R (FreeGroup X) where
  toLinearMap :=
    { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
      map_add' := fun f₁ f₂ => by simp
      map_smul' := fun r f => by simp }
  skew_Leibniz g₁ g₂:= by
    simp
    rw[freegroupmap, FreeGroup.toWord_mul, listmap_reduce, listmap_append, FreeGroup.mk_toWord]
    rfl
-- Apparently Lean does not get the toFun until we prove it fully. Provisional replacement:
-- noncomputable def foxderivative_lin {X R : Type*} [CommRing R] (x : X) :
-- R[FreeGroup X] →ₗ[R] R[FreeGroup X] :=
--  { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
--    map_add' := by simp
--    map_smul' := by simp}

-- TOASK : Maybe consider making some implicit again? Harder to type examples though.
-- With this, we may define de Alexander matrix.
noncomputable def AlexanderMatrix (n m : ℕ) (R : Type) [CommRing R] (α : Type)
(rels : Set (FreeGroup α)) (hrels : Fin m ≃ rels) (hα : Fin n ≃ α)
  : Matrix (Fin n) (Fin m) (R[Abelianization (PresentedGroup (rels))])  :=
 (fun i j => MonoidAlgebra.lift R R[Abelianization (PresentedGroup rels)] (FreeGroup α)
 -- Passing to right type
  (MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels)))
                  (MonoidHom.comp Abelianization.of (PresentedGroup.mk (rels))))
  ((foxderivative (hα i)).toLinearMap (single (hrels j : FreeGroup α) 1))) -- Defining from xᵢ, rⱼ.


-- Sanity check : notation is equivalent
example (R : Type) [CommRing R] (α : Type) (rels : Set (FreeGroup α)) : R[PresentedGroup rels] =
MonoidAlgebra R (PresentedGroup rels) := by rfl
-- TODO : Simpler notation

-- Sanity check : if we get a free group, empty matrix.
example : AlexanderMatrix 2 0 ℤ (Fin 2) (∅ : Set (FreeGroup (Fin 2)))
  (Equiv.trans finZeroEquiv (Equiv.Set.empty (FreeGroup (Fin 2))).symm) (by rfl) = 0
  := by apply Subsingleton.eq_zero

-- Sanity check : 2 generators with a simple relator (i.e. one generator alone)
-- give the expected (1 0) matrix.
noncomputable def testMatrix : Matrix (Fin 2) (Fin 1) (ℤ[Abelianization (PresentedGroup
({FreeGroup.of (0 : Fin 2)}))]) := (fun i _ => if i = 0 then 1 else 0)

example : AlexanderMatrix 2 1 ℤ (Fin 2) ({FreeGroup.of 0} : Set (FreeGroup (Fin 2)))
  (by apply Equiv.ofUnique) (by rfl) = testMatrix := by
  ext i j
  simp [AlexanderMatrix, testMatrix, foxderivative, freegroupmap, listmap, elementmap]
  fin_cases i
  · simp
    congr
    rw [PresentedGroup.one_of_mem]
    <;> rfl
  · simp

end maps_slowly
-- variable {R α : Type} [Ring R] (rels : Set (FreeGroup α))
-- #check MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels)))
-- Abelianization.of

section S_equivalence

variable {n m : ℕ} {S : Type*} [CommRing S]

def swapRows (r₁ r₂ : Fin n) (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  fun i j => A (Equiv.swap r₁ r₂ i) j

def swapCols (c₁ c₂ : Fin m) (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  fun i j => A i (Equiv.swap c₁ c₂ j)

def scaleRow (r : Fin n) (u : Sˣ) (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  fun i j => if i = r then (u : S) * A i j else A i j

def scaleCol (c : Fin m) (u : Sˣ) (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  fun i j => if j = c then A i j * (u : S) else A i j

def addRow (r₁ r₂ : Fin n) (_hne : r₁ ≠ r₂) (a : S) (A : Matrix (Fin n) (Fin m) S) :
Matrix (Fin n) (Fin m) S :=
  fun i j => if i = r₂ then A r₂ j + a * A r₁ j else A i j

def addCol (c₁ c₂ : Fin m) (_hne : c₁ ≠ c₂) (a : S) (A : Matrix (Fin n) (Fin m) S) :
Matrix (Fin n) (Fin m) S :=
  fun i j => if j = c₂ then A i c₂ + A i c₁ * a else A i j

def appendZeroCol (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin n) (Fin (m + 1)) S :=
  fun i j => Fin.lastCases 0 (fun j' => A i j') j

def stabilizeMatrix (A : Matrix (Fin n) (Fin m) S) : Matrix (Fin (n + 1)) (Fin (m + 1)) S :=
  fun i j =>
    Fin.lastCases
      (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => A i' j') j)
      i


inductive SEquivSeq : ℕ → ∀ {n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂],
    Matrix (Fin n₁) (Fin m₁) S₁ → Matrix (Fin n₂) (Fin m₂) S₂ → Prop where
  | refl {n m : ℕ} {S : Type u} [CommRing S] (A : Matrix (Fin n) (Fin m) S) :
      SEquivSeq 0 A A
  | swapRows {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (r₁ r₂ : Fin n₁) (rest : SEquivSeq k (swapRows r₁ r₂ A) C) :
      SEquivSeq (k + 1) A C
  | swapCols {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (c₁ c₂ : Fin m₁) (rest : SEquivSeq k (swapCols c₁ c₂ A) C) :
      SEquivSeq (k + 1) A C
  | scaleRow {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (r : Fin n₁) (u : S₁ˣ) (rest : SEquivSeq k (scaleRow r u A) C) :
      SEquivSeq (k + 1) A C
  | scaleCol {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (c : Fin m₁) (u : S₁ˣ) (rest : SEquivSeq k (scaleCol c u A) C) :
      SEquivSeq (k + 1) A C
  | addRow {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (r₁ r₂ : Fin n₁) (hne : r₁ ≠ r₂) (a : S₁) (rest : SEquivSeq k (addRow r₁ r₂ hne a A) C) :
      SEquivSeq (k + 1) A C
  | addCol {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (c₁ c₂ : Fin m₁) (hne : c₁ ≠ c₂) (a : S₁) (rest : SEquivSeq k (addCol c₁ c₂ hne a A) C) :
      SEquivSeq (k + 1) A C
  | addZeroCol {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (rest : SEquivSeq k (appendZeroCol A) C) :
      SEquivSeq (k + 1) A C
  | remZeroCol {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (rest : SEquivSeq k A C) :
      SEquivSeq (k + 1) (appendZeroCol A) C
  | stabilize {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (rest : SEquivSeq k (stabilizeMatrix A) C) :
      SEquivSeq (k + 1) A C
  | destabilize {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (rest : SEquivSeq k A C) :
      SEquivSeq (k + 1) (stabilizeMatrix A) C
  | mapRing {k n₁ m₁ n₂ m₂ : ℕ} {S₁ S' S₂ : Type u} [CommRing S₁] [CommRing S'] [CommRing S₂]
      {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
      (e : S₁ ≃+* S') (rest : SEquivSeq k (A.map e) C) :
      SEquivSeq (k + 1) A C


end S_equivalence

section Alexander_polynomials

def elementaryIdeal {n m : ℕ} {S : Type*} [CommRing S]
    (k : ℕ) (A : Matrix (Fin n) (Fin m) S) : Ideal S :=
  Ideal.span { d : S | ∃ (rows : Fin (n - k) ↪o Fin n) (cols : Fin (n - k) ↪o Fin m),
    d = (A.submatrix rows cols).det }

noncomputable def AlexanderPoly {n m : ℕ} {S : Type*} [CommRing S] [NormalizedGCDMonoid S]
    [DecidableEq S] (k : ℕ) (A : Matrix (Fin n) (Fin m) S) : S :=
  ((Finset.univ : Finset ((Fin (n - k) ↪o Fin n) × (Fin (n - k) ↪o Fin m))).image
    (fun p => (A.submatrix p.1 p.2).det)).gcd id

theorem elementaryIdeal_invariant_of_SEquivSeq
    {steps n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
    {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
    (h : SEquivSeq steps A C) (k : ℕ) :
    ∃ e : S₁ ≃+* S₂, Ideal.map e.toRingHom (elementaryIdeal k A) = elementaryIdeal k C := by
  induction h with
  | refl A =>
    exact ⟨RingEquiv.refl _, Ideal.map_id _⟩
  | swapRows r₁ r₂ rest ih => sorry
  | swapCols c₁ c₂ rest ih => sorry
  | scaleRow r u rest ih => sorry
  | scaleCol c u rest ih => sorry
  | addRow r₁ r₂ hne a rest ih => sorry
  | addCol c₁ c₂ hne a rest ih => sorry
  | addZeroCol rest ih => sorry
  | remZeroCol rest ih => sorry
  | stabilize rest ih => sorry
  | destabilize rest ih => sorry
  | mapRing e rest ih =>
    rcases ih with ⟨e', he'⟩
    refine ⟨e.trans e', ?_⟩
    sorry

theorem AlexanderPoly_invariant_of_SEquivSeq
    {steps n₁ m₁ n₂ m₂ : ℕ} {S₁ S₂ : Type u}
    [CommRing S₁] [NormalizedGCDMonoid S₁] [DecidableEq S₁]
    [CommRing S₂] [NormalizedGCDMonoid S₂] [DecidableEq S₂]
    {A : Matrix (Fin n₁) (Fin m₁) S₁} {C : Matrix (Fin n₂) (Fin m₂) S₂}
    (h : SEquivSeq steps A C) (k : ℕ) :
    ∃ e : S₁ ≃+* S₂, Associated (e (AlexanderPoly k A)) (AlexanderPoly k C) := by
  rcases elementaryIdeal_invariant_of_SEquivSeq h k with ⟨e, he⟩
  refine ⟨e, ?_⟩
  sorry

theorem alexander_elementaryIdeal_tietze_invariant
    {steps n₁ m₁ n₂ m₂ : ℕ} {R : Type} [CommRing R] {α β : Type}
    {rels₁ : Set (FreeGroup α)} {rels₂ : Set (FreeGroup β)}
    (hrels₁ : Fin m₁ ≃ rels₁) (hα : Fin n₁ ≃ α)
    (hrels₂ : Fin m₂ ≃ rels₂) (hβ : Fin n₂ ≃ β)
    (ht : Tietzeseq steps rels₁ rels₂) (k : ℕ) :
    ∃ e : R[Abelianization (PresentedGroup rels₁)] ≃+* R[Abelianization (PresentedGroup rels₂)],
      Ideal.map e.toRingHom (elementaryIdeal k (AlexanderMatrix n₁ m₁ R α rels₁ hrels₁ hα)) =
        elementaryIdeal k (AlexanderMatrix n₂ m₂ R β rels₂ hrels₂ hβ) := by
  sorry

open scoped MonoidAlgebra

theorem alexanderPoly_tietze_invariant
    {steps n₁ m₁ n₂ m₂ : ℕ} {R : Type} [CommRing R] {α β : Type}
    {rels₁ : Set (FreeGroup α)} {rels₂ : Set (FreeGroup β)}
    [NormalizedGCDMonoid (R[Abelianization (PresentedGroup rels₁)])]
    [DecidableEq (R[Abelianization (PresentedGroup rels₁)])]
    [NormalizedGCDMonoid (R[Abelianization (PresentedGroup rels₂)])]
    [DecidableEq (R[Abelianization (PresentedGroup rels₂)])]
    (hrels₁ : Fin m₁ ≃ rels₁) (hα : Fin n₁ ≃ α)
    (hrels₂ : Fin m₂ ≃ rels₂) (hβ : Fin n₂ ≃ β)
    (ht : Tietzeseq steps rels₁ rels₂) (k : ℕ) :
    ∃ e : R[Abelianization (PresentedGroup rels₁)] ≃+* R[Abelianization (PresentedGroup rels₂)],
      Associated
        (e (AlexanderPoly k (AlexanderMatrix n₁ m₁ R α rels₁ hrels₁ hα)))
        (AlexanderPoly k (AlexanderMatrix n₂ m₂ R β rels₂ hrels₂ hβ)) := by
  sorry

end Alexander_polynomials

section well_defined
open MonoidAlgebra


-- Now we want to check that AlexanderMatrix presents the same modules with equivalent presentations
-- Maybe α and β as subsets?
--theorem AlexanderMatrixWellDefinedness {n₁ n₂ n₃ n₄ : ℕ}
--(α β G R : Type) [CommRing R] [Group G] (rels₁ : Set (FreeGroup α)) (rels₂ : Set (FreeGroup β))
--(hα : Fin n₁ ≃ α) (hβ : Fin n₂ ≃ β) (hrels₁ : Fin n₃ ≃ rels₁) (hrels₂ : Fin n₄ ≃ rels₂)
--(p₁ : α → G) (p₂ : β → G)
--(h : PresentedGroup rels₁ ≃* PresentedGroup rels₂)
--: (AlexanderMatrix n₁ n₃ R α (rels₁) hrels₁ hα).map ((MonoidHom.comp (MonoidAlgebra.of R
--(Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom) =
--  AlexanderMatrix n₂ n₄ R β rels₂ hrels₂ hβ:= sorry
-- TODO : Continue the definition once we have the inductive definition to check the induction.
-- There are some issues with placing α and β in the same type. Maybe a Fin approach like below?

-- variable {n₁ n₂ n₃ n₄ : ℕ} (α β G R : Type) [CommRing R] [Group G] (rels₁ : Set (FreeGroup α))
--(rels₂ : Set (FreeGroup β)) (hα : Fin n₁ ≃ α) (hβ : Fin n₂ ≃ β) (hrels₁ : Fin n₃ ≃ rels₁)
--(hrels₂ : Fin n₄ ≃ rels₂) (p₁ : α → G) (p₂ : β → G)
--(h : PresentedGroup rels₁ ≃* PresentedGroup rels₂)
-- #check AlexanderMatrix n₁ n₃ R α (rels₁) hrels₁ hα
-- #check h.mapMatrix
-- #check ((MonoidHom.comp (MonoidAlgebra.of R
--(Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom)
-- #check ((MonoidHom.comp (MonoidAlgebra.of R
--(Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom)
-- #check MonoidAlgebra.lift R R[Abelianization (PresentedGroup rels₂)] (PresentedGroup rels₁)

-- First movement: adding/removing a trivial relator induces same quotient!
-- Simplification : take Fin n as type as it is finite.

--def EquivTietze1  {n : ℕ} (rels : Set (FreeGroup (Fin n))) (s : FreeGroup (Fin n))
--(hs : s ∈ Subgroup.normalClosure rels) : PresentedGroup rels ≃* PresentedGroup (rels ∪ {s}) := by
--  apply QuotientGroup.quotientMulEquivOfEq
--  apply le_antisymm
--  · apply Subgroup.normalClosure_mono
--    exact Set.subset_union_left
 -- · rw [Subgroup.normalClosure_union, sup_le_iff]
   -- refine ⟨by rfl, ?_⟩
    --rw [← Subgroup.normalClosure_subset_iff, Set.singleton_subset_iff]
    --norm_cast

--def EquivTietze1'  {n : ℕ} (rels : Set (FreeGroup (Fin n))) (s : FreeGroup (Fin n))
--(hsrels : s ∈ rels) (hs : s ∈ Subgroup.normalClosure (rels \ {s})) :
--PresentedGroup rels ≃* PresentedGroup (rels \ {s}) := by
--  refine MulEquiv.trans ?_ (EquivTietze1 (rels \ {s}) s hs).symm
--  have : rels = (rels \ {s}) ∪ {s} := by simp only [Set.union_singleton, hsrels,
--    Set.insert_sdiff_self_of_mem]
 -- exact MulEquiv.cast this

--variable {n : ℕ} (rels : Set (FreeGroup (Fin n))) (s : FreeGroup (Fin n))
-- #check (s , true)


-- Second movement : adding/removing a trivial generator (if it is trivial, there is a relator too)
-- First test
-- def Tietze2 {n m : ℕ} (relsₙ : Set (FreeGroup (Fin n))) (relsₘ : Set (FreeGroup (Fin m)))
--   {hlt : n < m} (hε : ∃ (y : Fin m), n ≤ y ∧ ∃ (ε : FreeGroup (Fin n)),
--   FreeGroup.of (y) * FreeGroup.map (fun (i : Fin n) => i.castLT (by exact lt_of_lt_of_le i.isLt
--   (le_of_lt hlt))) ε⁻¹ ∈ relsₘ) :
--   PresentedGroup relsₙ ≃* PresentedGroup relsₘ := by
--   unfold PresentedGroup
--   sorry

-- I think this looks better.
-- Simplification : assume y always will be taken as n (for each movement).
def EquivTietze2 {n : ℕ} (rels : Set (FreeGroup (Fin n))) (ε : FreeGroup (Fin n)) :
  PresentedGroup rels ≃* PresentedGroup ({FreeGroup.of (Fin.ofNat (n + 1) n ) * FreeGroup.map (fun (i : Fin n) => i.castLT (by exact lt_of_lt_of_le i.isLt (by simp))) ε⁻¹}) :=
  -- TODO : should be induced by inclusion.
  { toFun := PresentedGroup.toGroup (by intro r hrrels ; )
    invFun := _
    map_mul' := _
    left_inv := _
    right_inv := _
    }

variable {α β : Type} (rels : Set (FreeGroup (Fin α))) (rels' : Set (FreeGroup (Fin β))) (f : FreeGroup α →* FreeGroup β)

/- TODO : Complete the construction. Issue: we need a list with the added/removed
generators/relators. Is Prop enough ? I would like to pack the equivalences too.
But what type does that even have? Maybe I could define such a type inductively too? Like
Tietze ([Move 1 with r₁, Move 1 with r₂, Move 2 with yε])
-/


-- #check Group.IsFinitelyPresented


-- Maybe as a tree??
-- #check BinaryTree

def numNodes : BinaryTree Type → ℕ
  | BinaryTree.nil => 0
  | BinaryTree.node _ a b => a.numNodes + b.numNodes + 1


-- TODO : Continue Tietze theorem (current test: need inductive type)
theorem TestTietzeInduction {n₁ n₂ n₃ n₄ : ℕ}
(α β G R : Type) [CommRing R] [Group G] (rels₁ : Set (FreeGroup α)) (rels₂ : Set (FreeGroup β))
(hα : Fin n₁ ≃ α) (hβ : Fin n₂ ≃ β) (hrels₁ : Fin n₃ ≃ rels₁) (hrels₂ : Fin n₄ ≃ rels₂) :
    PresentedGroup rels₁ ≃* PresentedGroup rels₂ → True := by

  intro hiso_FPG

  sorry


end well_defined
/-
-- TODO : Check if we can simplify API for FreeGroup G = G
noncomputable def listid {G : Type*} [Group G] :
    List (G × Bool) → G
  | [] => (1 : G)
  | (y, true) :: w => y * listid w
  | (y, false) :: w => y⁻¹ * listid w

open Classical
noncomputable def freeid {G : Type*} [Group G] : FreeGroup G →* G := { toFun f := listid f.toWord
                                                                       map_one' := by simp [listid]
                                                                       map_mul' := by simp_rw
                                                                       [FreeGroup.toWord_mul]

                                                                                                 }

-- Huh, can't really express that "w can be seen as .of itself"
-- TOASK : What is this error of left_inv / right_inv?
example {G : Type*} [Group G] : FreeGroup G ≃* G := { toFun w := FreeGroup.lift (fun g => g) w
                                                      invFun g := FreeGroup.of g
                                                      map_mul' := by simp
                                                      left_inv := by unfold Function.LeftInverse ;
                                                      intro w ; simp ; sorry
                                                      right_inv := by unfold Function.RightInverse
                                                      Function.LeftInverse ; intro g ; simp }



variable {G H : Type} [Group G] [Group H] (f : G →* H)
#check QuotientGroup.quotientKerEquivRange f


#check Module.FinitePresentation
#check Module.Presentation
#check PresentedGroup
#check LinearMap.toMatrix
#check LinearMap.ker
-/
