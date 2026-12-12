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

-- TODO : Compare against Derivation struc
structure Derivation' (R G : Type*) [CommRing R] [Group G]
  extends MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G where
    skew_Leibniz (g₁ g₂ : G) : toLinearMap (MonoidAlgebra.single g₁ 1 * MonoidAlgebra.single g₂ 1)
      = toLinearMap (MonoidAlgebra.single g₁ 1) +
        MonoidAlgebra.single g₁ 1 * toLinearMap (MonoidAlgebra.single g₂ 1)


example {R G : Type} [CommRing R] [Group G](D : Derivation' R G) :
    ∀ n : ℕ, D.toLinearMap n = 0 := by
  -- For D(n)=0 it suffices D(1)=0
  intro n
  rw [←mul_one n]
  push_cast
  rw [← nsmul_eq_mul, LinearMap.map_smul_of_tower]
  apply smul_eq_zero_of_right

  -- Show through 1*1=1 that D(1)=0
  have h1 : D.toLinearMap 1 = 2 * D.toLinearMap 1 := by
    nth_rw 1 [←mul_one 1]
    nth_rw 1 2 [MonoidAlgebra.one_def]
    rw [D.skew_Leibniz 1 1]
    simp [←MonoidAlgebra.one_def]
    rw [two_mul]
  have h2 : D.toLinearMap 1 - D.toLinearMap 1 = 2 * D.toLinearMap 1 - D.toLinearMap 1 := by
    exact sub_left_inj.mpr h1
  simp at h2
  rw [two_mul, add_sub_assoc, sub_self, add_zero] at h2
  exact Eq.symm h2

-- TODO : Extend and add rest of props
end Derivation_stuff

section maps_slowly
open MonoidAlgebra Classical FreeGroup

noncomputable def elementmap {X R : Type*} [CommRing R] (x : X): X → MonoidAlgebra R (FreeGroup X) :=
  Pi.single x (single (of x) 1)

-- Checking Pi works as expected
example (n : ℕ): (elementmap n : ℕ → MonoidAlgebra ℤ (FreeGroup ℕ)) n = single (of n) 1 := by
  simp only [elementmap, Pi.single_eq_same]
example (n m : ℕ) (hneq : n ≠ m): (elementmap n : ℕ → MonoidAlgebra ℤ (FreeGroup ℕ)) m = 0 := by
  simp only [elementmap, ne_eq, hneq, not_false_eq_true, Pi.single_eq_of_ne']

-- Since
noncomputable def listmap {X R : Type*} [CommRing R] (x : X) :
    List (X × Bool) → MonoidAlgebra R (FreeGroup X)
  | [] => 0 -- Could prove that it makes sense: ∂1 = ∂(1·1) = 2∂1 => ∂1 = 0
  | (y, true) :: w => -- By skew
      elementmap x y +
      single (FreeGroup.of y) 1 * listmap x w
  | (y, false) :: w => -- Maybe useful to prove identity ∂x⁻¹ = -x⁻¹∂x
      -single (FreeGroup.of y)⁻¹ 1 * elementmap x y +
      single (FreeGroup.of y)⁻¹ 1 * listmap x w

noncomputable def freegroupmap {X R : Type*} [CommRing R] (x : X) :
    FreeGroup X → MonoidAlgebra R (FreeGroup X) := fun f => listmap x f.toWord

noncomputable def foxderivative {X R : Type*} [CommRing R] (x : X) :
    Derivation' R (FreeGroup X) where
  toLinearMap :=
    { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
      map_add' := fun f₁ f₂ => by simp
      map_smul' := fun r f => by simp }
  skew_Leibniz g₁ g₂:= by
    sorry --simp is useful!
-- Apparently Lean does not get the toFun until we prove it fully. Provisional replacement:
noncomputable def foxderivative_lin {X R : Type*} [CommRing R] (x : X) : R[FreeGroup X] →ₗ[R] R[FreeGroup X] :=
  { toFun := fun f => Finsupp.linearCombination R (freegroupmap x) f.coeff
    map_add' := by simp
    map_smul' := by simp}

-- Maybe consider making some implicit again? Harder to type examples though.
noncomputable def AlexanderMatrix (n m : ℕ) (R : Type) [CommRing R] (α : Type) (rels : Set (FreeGroup α))
  (hrels : Fin m ≃ rels) (hα : Fin n ≃ α)
  : Matrix (Fin n) (Fin m) (R[(Abelianization (PresentedGroup (rels)))])  :=
 -- Still uses foxderivative_lin
 (fun i j => lift R R[Abelianization (PresentedGroup rels)] (FreeGroup α) -- Define over generators
  (MonoidHom.comp (MonoidAlgebra.of R (Abelianization (PresentedGroup rels)))
                  (MonoidHom.comp Abelianization.of (PresentedGroup.mk (rels))))
  (foxderivative_lin (hα i) (single (hrels j) 1)))


-- Sanity check : notation is equivalent
example (R : Type) [CommRing R] (α : Type) (rels : Set (FreeGroup α)) : R[PresentedGroup rels] = MonoidAlgebra R (PresentedGroup rels) := by rfl
-- TODO : Simpler notation


example : AlexanderMatrix 2 0 ℤ (Fin 2) (∅ : Set (FreeGroup (Fin 2)))
  (Equiv.trans finZeroEquiv (Equiv.Set.empty (FreeGroup (Fin 2))).symm) (by rfl) = Matrix (Fin 2) (Fin 0) (ℤ[Abelianization (PresentedGroup (∅ : Set (FreeGroup (Fin 2))))]) :=
-- Type issues. Ups.

example : AlexanderMatrix 2 1 ℤ (Fin 2) ({FreeGroup.of 0} : Set (FreeGroup (Fin 2)))
  (by apply Equiv.ofUnique) (by rfl) = Matrix (Fin 2) (Fin 1) (ℤ[Abelianization (PresentedGroup ({FreeGroup.of 0}))])) := sorry

example : Fin 1 ≃ ({FreeGroup.of 0} : Set (FreeGroup (Fin 2))) := by apply Equiv.ofUnique


end maps_slowly
