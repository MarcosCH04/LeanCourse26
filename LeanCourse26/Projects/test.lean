module

public import Mathlib

public section

#click_suggestions

-- structure Tietze1 where
--   X : Type
--   Y : Type
--   R : Set (FreeGroup X)
--   S : Set (FreeGroup Y)
--   X_eq_Y : X = Y
--   s : FreeGroup Y
--   s_in_Y : s ∈ S
--   R_eq_S_insert_s : R = S ∪ {s}

universe u

structure Tietze1 where
  X : Type
  R : Set (FreeGroup X)
  S : Set (FreeGroup X)
  s : FreeGroup X
  s_in_NR : s ∈ Subgroup.normalClosure R
  S_eq_Rus : S = R ∪ {s}

#check PresentedGroup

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
variable {x y : Prop}
#check And.intro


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

#check Group.IsFinitelyPresented

def toyInv (G : Type*) [CommGroup G] : G ≃* G where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by simp [mul_comm]

variable (R G : Type*) [Ring R] [Group G]

#check Derivation
#check Pi.single
-- Tests on ifelse and δᵢⱼ constructions
def f (i : ℕ) : ℕ → ℕ := fun n : ℕ ↦ if n = i then 0 else 1

def g : ℕ → ℕ := fun n ↦ n

variable (R G : Type) [CommRing R] [Group G]



structure Derivation' (R G : Type*) [CommRing R] [Group G]
  extends MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G where
    skew_Leibniz (g₁ g₂ : G) : toLinearMap (MonoidAlgebra.single g₁ 1 * MonoidAlgebra.single g₂ 1)
      = toLinearMap (MonoidAlgebra.single g₁ 1) +
        MonoidAlgebra.single g₁ 1 * toLinearMap (MonoidAlgebra.single g₂ 1)

#check map_one


example (D : Derivation' R G) : ∀ n : ℕ, D.toLinearMap n = 0 := by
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

example : (1 : MonoidAlgebra R G) = MonoidAlgebra.single (1 : G) (1 : R) :=
  MonoidAlgebra.one_def

example : MonoidAlgebra.of R G (1 : G) = (1 : MonoidAlgebra R G) :=
  map_one (MonoidAlgebra.of R G)

example : (1 : MonoidAlgebra R G) = MonoidAlgebra.of R G (1 : G):= by
  exact map_one (MonoidAlgebra.of R G)


-- -- Checking that we can define them : we need noncomputable
-- -- for skewleibniz! MonoidAlgebra is not computable
-- variable {X : Type}
-- noncomputable
-- def FreeGroupDerivative : Derivation' R (FreeGroup X) where
--   toFun g := 0
--   map_add' := by intro _ _ ; exact Eq.symm (AddZeroClass.zero_add 0)
--   map_smul' := by intro _ m ; (expose_names; exact Eq.symm (smul_zero ((RingHom.id R) m_1)))
--   skew_Leibniz := by intro g1 g2 ; simp

-- def AG {} [PresentedGroup ]


open Classical
open MonoidAlgebra
noncomputable def FoxGeneratorMap {X R : Type*} [CommRing R] (x : X) :
    X → MonoidAlgebra R (FreeGroup X) := Pi.single x 1

noncomputable def FoxWordDeriv {X R : Type*} [CommRing R] (x : X) :
    List (X × Bool) → MonoidAlgebra R (FreeGroup X)
  | [] => 0
  | (y, true) :: w =>
      FoxGeneratorMap x y +
      single (FreeGroup.of y) 1 * FoxWordDeriv x w
  | (y, false) :: w =>
      -single (FreeGroup.of y)⁻¹ 1 * FoxGeneratorMap x y +
      single (FreeGroup.of y)⁻¹ 1 * FoxWordDeriv x w

noncomputable def FoxGeneratorMap' {X R : Type*} [CommRing R] (x : X) (g : FreeGroup X) :
    MonoidAlgebra R (FreeGroup X) :=
  FoxWordDeriv x g.toWord


noncomputable def PartialFoxDeriv {X R : Type*} [CommRing R] (x : X) :
    Derivation' R (FreeGroup X) where
  toLinearMap :=
    { toFun := fun f => Finsupp.linearCombination R (FoxGeneratorMap' x) f.coeff
      map_add' := fun f₁ f₂ => by simp
      map_smul' := fun r f => by simp }
  skew_Leibniz g₁ g₂ := sorry -- simp

noncomputable def AlexanderMatrix {n m : ℕ} {R : Type*} [CommRing R] (α : Type) (rels : Set (FreeGroup α))
  [Fintype α] [Finite rels] (hres' : Fintype rels) (hα : Fintype.card α = n)
  : Matrix (Fin n) (Fin m) (MonoidAlgebra R (Abelianization (PresentedGroup (rels))))  :=
 (fun i j ↦ Abelianization (ρ (PartialFoxDeriv (BiyAlphan i) BiyRelsm j)))

#check Coe
#check PresentedGroup
#check Abelianization
#check Module.FinitePresentation
#check Set.matrix
#check Derivation'
variable (α : Type)

variable (n : ℕ)
#check Fin n
#check Determinant



def FreeGroupDerivative (X : Type*) : Derivation' R (FreeGroup X) where
  toFun := MonoidAlgebra.lift R (MonoidAlgebra R (FreeGroup X)) (FreeGroup X)
     -- Need to define δᵢⱼ: FreeGroup X → R[FreeGroup X]
  map_add' := sorry
  map_smul' := sorry
  skew_Leibniz := sorry




variable (f : G →* MonoidAlgebra R G)
-- Have to ask R commutative!
#check MonoidAlgebra.lift R (MonoidAlgebra R G) G f
variable (X : Type)
#check FreeGroup.lift (fun (x : FreeGroup X) => (x : FreeGroup X))
#check MonoidHom.mk'

#check Group.IsFinitelyPresented
#check PresentedGroup
