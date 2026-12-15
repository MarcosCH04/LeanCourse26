module

public import Mathlib

#click_suggestions

universe u

section algebra_under

def Tietze1' {α : Type*} {X: Set α} (R S : Set (FreeGroup X)) (s : FreeGroup X) {t : Set (FreeGroup X)} (s_in_NR : s ∈ Subgroup.normalClosure R) (S_eq_Rus : S = R ∪ {s}):=
  have hst : S.MapsTo (MonoidHom.id (FreeGroup X)) (Subgroup.normalClosure R) := by
    unfold Set.MapsTo
    intro x hx
    simp
    rw [S_eq_Rus] at hx
    apply Set.mem_or_mem_of_mem_union at hx
    sorry
  PresentedGroup.map (MonoidHom.id (FreeGroup X)) hst


#check Tietze1'

#check PresentedGroup.map (MonoidHom.id (FreeGroup X))

def Tietze1'' {α : Type*} {X: Set α} (R : Set (FreeGroup X)) (s : FreeGroup X) (hs : s ∈ Subgroup.normalClosure R) : (PresentedGroup (R ∪ {s})) ≃* (PresentedGroup R) := by
  apply QuotientGroup.quotientMulEquivOfEq
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x (hx | rfl)
    · exact Subgroup.subset_normalClosure hx
    · exact hs
  · exact Subgroup.normalClosure_mono Set.subset_union_left

def Tietze2'' {α : Type*} {X: Set α} (R : Set (FreeGroup X)) (y : α) (ξ : FreeGroup X) : (PresentedGroup (R ∪ {y * ξ⁻¹})) ≃* (PresentedGroup R) := by


#check QuotientGroup.coe_mk'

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
    ∀ g : G, D.toLinearMap (MonoidAlgebra.of R G (g⁻¹)) = - MonoidAlgebra.of R G (g⁻¹) * D.toLinearMap (MonoidAlgebra.of R G g) := by
  intro g
  -- Use Derivation'_zero over 1 = g⁻¹ * g
  have : 0 = D.toLinearMap (MonoidAlgebra.of R G (g⁻¹)) + MonoidAlgebra.of R G (g⁻¹) * D.toLinearMap (MonoidAlgebra.of R G g) := by
    rw [← Derivation'_zero D 1, ← mul_inv_cancel g⁻¹, inv_inv, ← mul_one (1:R),
    ← MonoidAlgebra.single_mul_single, D.skew_Leibniz, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
  rw [← zero_add (-(MonoidAlgebra.of R G) g⁻¹ * D.toLinearMap ((MonoidAlgebra.of R G) g)), this]
  simp only [MonoidAlgebra.of_apply, neg_mul, add_neg_cancel_right]

-- TODO : Extend and add rest of props
end Derivation_stuff

section maps_slowly
open MonoidAlgebra Classical FreeGroup

-- We want to define foxderivative, therefore R[FreeGroup X] →ₗ[R] R[FreeGroup X].

-- We can define from just X → R[FreeGroup X] as a Kronecker delta.
noncomputable def elementmap {X R : Type*} [CommRing R] (x : X): X → MonoidAlgebra R (FreeGroup X) :=
  Pi.single x (single (of x) 1)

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


-- Now we may extend from FreeGroup X to the MonoidAlgebra
noncomputable def foxderivative {X R : Type*} [CommRing R] (x : X) :
    Derivation' R (FreeGroup X) where
  toLinearMap :=
    { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
      map_add' := fun f₁ f₂ => by simp
      map_smul' := fun r f => by simp }
  skew_Leibniz g₁ g₂:= by
    sorry --simp is useful!
    -- TODO : Prove this, so that we can replace foxderivative_lin

-- Apparently Lean does not get the toFun until we prove it fully. Provisional replacement:
noncomputable def foxderivative_lin {X R : Type*} [CommRing R] (x : X) : R[FreeGroup X] →ₗ[R] R[FreeGroup X] :=
  { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
    map_add' := by simp
    map_smul' := by simp}

-- TOASK : Maybe consider making some implicit again? Harder to type examples though.
-- With this, we may define de Alexander matrix.
noncomputable def AlexanderMatrix (n m : ℕ) (R : Type) [CommRing R] (α : Type) (rels : Set (FreeGroup α))
  (hrels : Fin m ≃ rels) (hα : Fin n ≃ α)
  : Matrix (Fin n) (Fin m) (R[Abelianization (PresentedGroup (rels))])  :=
 -- TODO : Still uses foxderivative_lin!
 (fun i j => lift R R[Abelianization (PresentedGroup rels)] (FreeGroup α) -- Passing to right type
  (MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels)))
                  (MonoidHom.comp Abelianization.of (PresentedGroup.mk (rels))))
  (foxderivative_lin (hα i) (single (hrels j) 1))) -- Defining from xᵢ, rⱼ.


-- Sanity check : notation is equivalent
example (R : Type) [CommRing R] (α : Type) (rels : Set (FreeGroup α)) : R[PresentedGroup rels] = MonoidAlgebra R (PresentedGroup rels) := by rfl
-- TODO : Simpler notation

-- Sanity check : if we get a free group, empty matrix.
example : AlexanderMatrix 2 0 ℤ (Fin 2) (∅ : Set (FreeGroup (Fin 2)))
  (Equiv.trans finZeroEquiv (Equiv.Set.empty (FreeGroup (Fin 2))).symm) (by rfl) = 0 := by apply Subsingleton.eq_zero

-- Sanity check : 2 generators with a simple relator (i.e. one generator alone)
-- give the expected (1 0) matrix.
noncomputable def testMatrix : Matrix (Fin 2) (Fin 1) (ℤ[Abelianization (PresentedGroup ({FreeGroup.of (0 : Fin 2)}))]) := (fun i _ => if i = 0 then 1 else 0)

example : AlexanderMatrix 2 1 ℤ (Fin 2) ({FreeGroup.of 0} : Set (FreeGroup (Fin 2)))
  (by apply Equiv.ofUnique) (by rfl) = testMatrix := by
  ext i j
  simp [AlexanderMatrix, testMatrix, foxderivative_lin, freegroupmap, listmap, elementmap]
  fin_cases i
  · simp
    congr
    rw [PresentedGroup.one_of_mem]
    <;> rfl
  · simp

end maps_slowly
-- variable {R α : Type} [Ring R] (rels : Set (FreeGroup α))
-- #check MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels))) Abelianization.of

section well_defined
open MonoidAlgebra
-- Now we want to check that AlexanderMatrix presents the same modules with equivalent presentations
-- Maybe α and β as subsets?
theorem AlexanderMatrixWellDefinedness {n₁ n₂ n₃ n₄ : ℕ}
(α β G R : Type) [CommRing R] [Group G] (rels₁ : Set (FreeGroup α)) (rels₂ : Set (FreeGroup β))
(hα : Fin n₁ ≃ α) (hβ : Fin n₂ ≃ β) (hrels₁ : Fin n₃ ≃ rels₁) (hrels₂ : Fin n₄ ≃ rels₂)
(p₁ : α → G) (p₂ : β → G)
(h : PresentedGroup rels₁ ≃* PresentedGroup rels₂)
: (AlexanderMatrix n₁ n₃ R α (rels₁) hrels₁ hα).map ((MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom) =
AlexanderMatrix n₂ n₄ R β rels₂ hrels₂ hβ:= sorry
-- TODO : Continue the definition once we have the inductive definition to check the induction.
-- There are some issues with placing α and β in the same type. Maybe a Fin approach like below?

-- variable {n₁ n₂ n₃ n₄ : ℕ} (α β G R : Type) [CommRing R] [Group G] (rels₁ : Set (FreeGroup α)) (rels₂ : Set (FreeGroup β)) (hα : Fin n₁ ≃ α) (hβ : Fin n₂ ≃ β) (hrels₁ : Fin n₃ ≃ rels₁) (hrels₂ : Fin n₄ ≃ rels₂) (p₁ : α → G) (p₂ : β → G) (h : PresentedGroup rels₁ ≃* PresentedGroup rels₂)
-- #check AlexanderMatrix n₁ n₃ R α (rels₁) hrels₁ hα
-- #check h.mapMatrix
-- #check ((MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom)
-- #check ((MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels₂))) Abelianization.of).comp h.toMonoidHom)
-- #check MonoidAlgebra.lift R R[Abelianization (PresentedGroup rels₂)] (PresentedGroup rels₁)

-- First movement: adding/removing a trivial relator induces same quotient!
-- Simplification : take Fin n as type as it is finite.
def Tietze1  {n : ℕ} (rels : Set (FreeGroup (Fin n))) (s : FreeGroup (Fin n)) (hs : s ∈ Subgroup.normalClosure rels) : PresentedGroup rels ≃* PresentedGroup (rels ∪ {s}) := by
  apply QuotientGroup.quotientMulEquivOfEq
  apply le_antisymm
  · apply Subgroup.normalClosure_mono
    exact Set.subset_union_left
  · rw [Subgroup.normalClosure_union, sup_le_iff]
    refine ⟨by rfl, ?_⟩
    rw [← Subgroup.normalClosure_subset_iff, Set.singleton_subset_iff]
    norm_cast


-- Second movement : adding/removing a trivial generator (if it is trivial, there is a relator too)
-- First test
-- def Tietze2 {n m : ℕ} (relsₙ : Set (FreeGroup (Fin n))) (relsₘ : Set (FreeGroup (Fin m)))
--   {hlt : n < m} (hε : ∃ (y : Fin m), n ≤ y ∧ ∃ (ε : FreeGroup (Fin n)), FreeGroup.of (y) * FreeGroup.map (fun (i : Fin n) => i.castLT (by exact lt_of_lt_of_le i.isLt (le_of_lt hlt))) ε⁻¹ ∈ relsₘ) :
--   PresentedGroup relsₙ ≃* PresentedGroup relsₘ := by
--   unfold PresentedGroup
--   sorry

-- I think this looks better.
-- Simplification : assume m big enough, and y always will be taken as n (for each movement).
def Tietze2' {n m : ℕ} (rels : Set (FreeGroup (Fin n)))
  {hlt : n < m} (ε : FreeGroup (Fin n)) :
  PresentedGroup rels ≃* PresentedGroup ({FreeGroup.of (Fin.ofNat (n + 1) n ) * FreeGroup.map (fun (i : Fin n) => i.castLT (by exact lt_of_lt_of_le i.isLt (by simp))) ε⁻¹}) := by
  simp
  unfold PresentedGroup
  -- TODO : should be induced by inclusion.
  sorry

/- TODO : Complete the construction. Issue: we need a list with the added/removed
generators/relators. Is Prop enough ? I would like to pack the equivalences too.
But what type does that even have? Maybe I could define such a type inductively too? Like
Tietze ([Move 1 with r₁, Move 1 with r₂, Move 2 with yε])
-/
def TietzeSeq {n m : Type*} {rels : Set (FreeGroup (Fin n))} : ℕ → Type
  | 0 => PresentedGroup rels ≃* PresentedGroup rels
  | k + 1 => TietzeSeq k


#check Group.IsFinitelyPresented

-- inductive Tietzeseq :
--     ℕ → ∀ {α β : Type u}, Set (FreeGroup α) → Set (FreeGroup β) → Prop where
--  | refl {α : Type u} (P : Set (FreeGroup α)) :
--       Tietzeseq 0 P P
--   | T1' {n : ℕ} {α β : Type u} {P R : Set (FreeGroup α)} {Q : Set (FreeGroup β)}
--       (h : Tietze1' P R) (rest : Tietzeseq n R Q) :
--       Tietzeseq (n + 1) P Q
--   | T1'' {n : ℕ} {α β : Type u} {P R : Set (FreeGroup α)} {Q : Set (FreeGroup β)}
--       (h : Tietze1'' P R) (rest : Tietzeseq n R Q) :
--       Tietzeseq (n + 1) P Q
--   | T2' {n : ℕ} {α γ β : Type u} [Finite γ]
--       {P : Set (FreeGroup α)} {R : Set (FreeGroup γ)} {Q : Set (FreeGroup β)}
--       (h : Tietze2' P R) (rest : Tietzeseq n R Q) :
--       Tietzeseq (n + 1) P Q
--   | T2'' {n : ℕ} {α γ β : Type u} [Finite γ]
--       {P : Set (FreeGroup α)} {R : Set (FreeGroup γ)} {Q : Set (FreeGroup β)}
--       (h : Tietze2'' P R) (rest : Tietzeseq n R Q) :
--       Tietzeseq (n + 1) P Q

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
                                                                       map_mul' := by simp_rw [FreeGroup.toWord_mul]

                                                                                                                   }

-- Huh, can't really express that "w can be seen as .of itself"
-- TOASK : What is this error of left_inv / right_inv?
example {G : Type*} [Group G] : FreeGroup G ≃* G := { toFun w := FreeGroup.lift (fun g => g) w
                                                      invFun g := FreeGroup.of g
                                                      map_mul' := by simp
                                                      left_inv := by unfold Function.LeftInverse ; intro w ; simp ; sorry
                                                      right_inv := by unfold Function.RightInverse Function.LeftInverse ; intro g ; simp }



variable {G H : Type} [Group G] [Group H] (f : G →* H)
#check QuotientGroup.quotientKerEquivRange f


#check Module.FinitePresentation
#check Module.Presentation
#check PresentedGroup
#check LinearMap.toMatrix
#check LinearMap.ker
-/
