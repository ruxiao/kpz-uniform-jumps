import JumpUniformVerticalMoment

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Directional LPP.Landscape
namespace KpzJumpAudit

theorem uniform_direction_prices_reflect (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    let p (w : ℝ) := label uniformWeights (deriv (simplex uniformWeights) w)
    p (1-v)=price uniformWeights (p v) ∧ price uniformWeights (p (1-v))=p v := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  let q := price uniformWeights p
  have hp : (∫ t,t ∂uniformWeights)<p := mean_lt_label uniform_conditionB d
  have hq : (∫ t,t ∂uniformWeights)<q := mean_lt_price uniform_conditionB hp
  have hv' : 1-v∈Ioo (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have hc : v∈simplexContacts uniformWeights d :=
    deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  have hreflect : LPP.Shape.slope uniformWeights q = -d := by
    unfold q LPP.Shape.slope
    rw [price_price uniform_conditionB hp]
    have hs := slope_label uniform_conditionB d
    change p-price uniformWeights p=d at hs
    linarith
  have hct : 1-v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights q) := by
    rw [hreflect]
    exact reflect_simplex_contact uniform_conditionB hc
  have hder := deriv_simplex_contact uniform_conditionB hq hct ((simplex_regular uniform_conditionB).1 _ hv')
  change label uniformWeights (deriv (simplex uniformWeights) (1-v))=q ∧
    price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) (1-v)))=p
  rw [hder,label_slope uniform_conditionB hq,price_price uniform_conditionB hp]
  exact ⟨rfl,rfl⟩

#print axioms uniform_direction_prices_reflect
end KpzJumpAudit
