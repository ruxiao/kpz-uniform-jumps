import JumpShapeMeanLimit
import JumpWidth

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def shapeDeficit (μ : Measure ℝ) [IsProbabilityMeasure μ] (d x : ℝ) :=
  LPP.Landscape.intercept (simplex μ) d+d*x-simplex μ x

def deficitSet (μ : Measure ℝ) [IsProbabilityMeasure μ] (d s : ℝ) :=
  {x | x∈Icc (0:ℝ) 1 ∧ shapeDeficit μ d x≤s}

/-- Diameter of the compact convex sublevel; this equals its length. -/
def deficitWidth (μ : Measure ℝ) [IsProbabilityMeasure μ] (d s : ℝ) :=
  sSup {u : ℝ | ∃ x∈deficitSet μ d s,∃ y∈deficitSet μ d s,u=|x-y|}

theorem deficit_nonnegative (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0≤shapeDeficit μ d x := by
  have H := (intercept_max hμ d).2 (show simplex μ x-d*x∈(fun u => simplex μ u-d*u) '' Icc 0 1 from ⟨x,hx,rfl⟩)
  unfold shapeDeficit;linarith

theorem deficit_contact (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) : ∃ x∈Icc (0:ℝ) 1,shapeDeficit μ d x=0 := by
  obtain ⟨x,hx,h⟩ := (intercept_max hμ d).1
  exact ⟨x,hx,by unfold shapeDeficit;linarith⟩

theorem deficit_convex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (d : ℝ)
    (x y a b : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a*x+b*y∈Icc (0:ℝ) 1 ∧
      shapeDeficit μ d (a*x+b*y)≤a*shapeDeficit μ d x+b*shapeDeficit μ d y := by
  have hh := (simplex_concave hμ).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hh
  exact ⟨by simpa only [smul_eq_mul] using (convex_Icc (0:ℝ) 1) hx hy ha hb hab,
    by
      unfold shapeDeficit
      have he : a*(LPP.Landscape.intercept (simplex μ) d+d*x)+b*(LPP.Landscape.intercept (simplex μ) d+d*y)=LPP.Landscape.intercept (simplex μ) d+d*(a*x+b*y) := by
        linear_combination (LPP.Landscape.intercept (simplex μ) d)*hab
      linarith only [hh,he]⟩

theorem deficitWidth_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (d s : ℝ) :
    BddAbove {u : ℝ | ∃ x∈deficitSet μ d s,∃ y∈deficitSet μ d s,u=|x-y|} := by
  refine ⟨1,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨hx0,hx1⟩ := hx.1
  obtain ⟨hy0,hy1⟩ := hy.1
  rw [abs_le];constructor <;> linarith

theorem distance_le_deficitWidth (μ : Measure ℝ) [IsProbabilityMeasure μ] (d s x y : ℝ)
    (hx : x∈deficitSet μ d s) (hy : y∈deficitSet μ d s) :
    |x-y|≤deficitWidth μ d s :=
  le_csSup (deficitWidth_bdd μ d s) ⟨x,hx,y,hy,rfl⟩

theorem deficitWidth_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d s L : ℝ) (hs : 0≤s)
    (h : ∀ x∈deficitSet μ d s,∀ y∈deficitSet μ d s,|x-y|≤L) : deficitWidth μ d s≤L := by
  obtain ⟨x,hx,h0⟩ := deficit_contact μ hμ d
  refine csSup_le ⟨0,x,⟨hx,by linarith⟩,x,⟨hx,by linarith⟩,by simp⟩ ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

theorem deficitWidth_contract (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d s K : ℝ) (hs : 0≤s) (hK : 1≤K) :
    deficitWidth μ d (K*s)≤K*deficitWidth μ d s := by
  obtain ⟨v,hv,hv0⟩ := deficit_contact μ hμ d
  have hK' : 0<K := by linarith
  let a := 1/K
  have ha : 0≤a := by unfold a;positivity
  have ha1 : a≤1 := (div_le_iff₀ hK').mpr (by linarith)
  apply deficitWidth_le μ hμ d (K*s) _ (by positivity)
  intro x hx y hy
  let X := a*x+(1-a)*v
  let Y := a*y+(1-a)*v
  have hX := deficit_convex μ hμ d x v a (1-a) hx.1 hv ha (by linarith) (by ring)
  have hY := deficit_convex μ hμ d y v a (1-a) hy.1 hv ha (by linarith) (by ring)
  have hax : a*(K*s)=s := by unfold a;field_simp
  have hX' : X∈deficitSet μ d s :=
    ⟨hX.1,by
      change shapeDeficit μ d (a*x+(1-a)*v)≤s
      have h := hX.2
      rw [hv0,mul_zero,add_zero] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hx.2 ha).trans_eq hax)⟩
  have hY' : Y∈deficitSet μ d s :=
    ⟨hY.1,by
      change shapeDeficit μ d (a*y+(1-a)*v)≤s
      have h := hY.2
      rw [hv0,mul_zero,add_zero] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hy.2 ha).trans_eq hax)⟩
  have h := distance_le_deficitWidth μ d s X Y hX' hY'
  have he : X-Y=a*(x-y) := by unfold X Y;ring
  rw [he,abs_mul,abs_of_nonneg ha] at h
  have hh := mul_le_mul_of_nonneg_left h hK'.le
  have he' : K*a=1 := by unfold a;field_simp
  rwa [←mul_assoc,he',one_mul] at hh

/-- At least a fixed inverse-time width is contained in the small
sublevel: contract a boundary point toward a supporting contact. -/
theorem deficitWidth_inverse_time (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) :
    ∃ B : ℝ,1≤B ∧ ∀ T A : ℝ,1≤T → 1≤A →
      1/(2*B)≤T*deficitWidth μ d (A/T) := by
  let B := 1+|shapeDeficit μ d 0|+|shapeDeficit μ d 1|
  have hB : 1≤B := by unfold B;linarith [abs_nonneg (shapeDeficit μ d 0),abs_nonneg (shapeDeficit μ d 1)]
  refine ⟨B,hB,?_⟩
  intro T A hT hA
  have hT' : 0<T := by linarith
  have hB' : 0<B := by linarith
  obtain ⟨u,hu,hu0⟩ := deficit_contact μ hμ d
  let v : ℝ := if u≤1/2 then 1 else 0
  have hv : v∈Icc (0:ℝ) 1 := by unfold v;split <;> norm_num
  have hvsep : 1/2≤|v-u| := by
    unfold v
    split
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith [hu.1])]
      linarith
  have hvB : shapeDeficit μ d v≤B := by
    unfold v B
    split <;> linarith [le_abs_self (shapeDeficit μ d 0),le_abs_self (shapeDeficit μ d 1),
      abs_nonneg (shapeDeficit μ d 0),abs_nonneg (shapeDeficit μ d 1)]
  let a := 1/(T*B)
  have ha : 0≤a := by unfold a;positivity
  have ha1 : a≤1 := (div_le_iff₀ (by positivity : 0<T*B)).mpr (by nlinarith only [mul_le_mul hT hB (by norm_num : 0≤(1:ℝ)) (by linarith : 0≤T)])
  let z := a*v+(1-a)*u
  have hz := deficit_convex μ hμ d v u a (1-a) hv hu ha (by linarith) (by ring)
  have he : a*B=1/T := by unfold a;field_simp
  have hzu : z∈deficitSet μ d (A/T) := ⟨hz.1,by
    have h := mul_le_mul_of_nonneg_left hvB ha
    have h' := div_le_div_of_nonneg_right hA hT'.le
    change shapeDeficit μ d (a*v+(1-a)*u)≤A/T
    have h0 := hz.2
    rw [hu0,mul_zero,add_zero] at h0
    exact h0.trans (h.trans (he.le.trans h'))⟩
  have huu : u∈deficitSet μ d (A/T) := ⟨hu,by rw [hu0];positivity⟩
  have h := distance_le_deficitWidth μ d (A/T) z u hzu huu
  have he' : z-u=a*(v-u) := by unfold z;ring
  rw [he',abs_mul,abs_of_nonneg ha] at h
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hvsep ha).trans h) hT'.le
  have he'' : T*(a*(1/2))=1/(2*B) := by unfold a;field_simp <;> ring
  rwa [he''] at hh

#print axioms deficitWidth_contract
#print axioms deficitWidth_inverse_time
end KpzJumpAudit.FiniteLPP
