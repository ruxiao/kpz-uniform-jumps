import JumpMatrixMoment

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem cutBin_mem (W c : ℝ) (s m T n x : ℕ) (hW : 1≤W)
    (hc : 0≤c ∧ c≤T) (hn : n≤m) (hx : s≤x ∧ x≤s+m*T) :
    cutBin W c s n x ∈ Finset.Icc (-(m*T:ℤ)-1) ((m*T:ℤ)+1) := by
  have hW' : 0<W := by linarith
  have H : (n:ℝ)*c≤(m:ℝ)*T :=
    (mul_le_mul_of_nonneg_left hc.2 (by positivity : 0≤(n:ℝ))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  have H0 : 0≤(n:ℝ)*c := mul_nonneg (by positivity) hc.1
  have hs : (s:ℝ)≤x := by exact_mod_cast hx.1
  have hs' : (x:ℝ)≤s+(m:ℝ)*T := by exact_mod_cast hx.2
  have hlow : -(m:ℝ)*T≤((x:ℝ)-s-(n:ℝ)*c)/W := by
    apply (le_div_iff₀ hW').mpr
    nlinarith only [H,hs,mul_nonneg (show 0≤(m:ℝ)*T by positivity) (show 0≤W-1 by linarith)]
  have hhigh : ((x:ℝ)-s-(n:ℝ)*c)/W≤(m:ℝ)*T := by
    apply (div_le_iff₀ hW').mpr
    nlinarith only [H0,hs',mul_nonneg (show 0≤(m:ℝ)*T by positivity) (show 0≤W-1 by linarith)]
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · have h := (Int.floor_le (((x:ℝ)-s-(n:ℝ)*c)/W)).trans hhigh
    change (cutBin W c s n x:ℝ)≤_ at h
    exact_mod_cast (show (cutBin W c s n x:ℝ)≤(m:ℝ)*T+1 by linarith)

theorem endpoint_exp_integrable (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d θ A : ℝ) (hθ : 0≤θ) (hA : 0<A) :
    Integrable (fun ω => Real.exp (θ*(endpointScore y ω b d/A))) (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_bound (measurable_const.mul ((endpoint_score_measurable y b d).div_const A)).exp.aestronglyMeasurable
    (Real.exp (θ*((n:ℝ)*(1+|b|+|d|)/A))) ?_
  filter_upwards [bounded_weights_ae n μ hμ] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((le_abs_self _).trans (endpoint_abs_bound y ω b d hω)) hA.le) hθ

/-- Exponential moment at arbitrary multiple of a slab length, using
actual optimal paths and independent time slices. -/
theorem conditionB_longEndpoint_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧ ∃ θ δ C : ℝ,0<θ ∧ 0<δ ∧ 1≤C ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T → ∀ (m : ℕ) (y : Fin (m*T+1)),
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
        (∫ ω,Real.exp (θ*(endpointScore y ω b d/A))
          ∂Measure.infinitePi (fun _ : Site (m*T) => (μ : Measure ℝᵒᵈ)))≤
          C^m*decay δ ⌊((y.val:ℝ)-(m:ℝ)*c)/W⌋ 0 := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,θ,δ,C0,hθ,hδ,hC0,hbin⟩ := conditionB_bin_exp_decay μ hμ d
  obtain ⟨Z,hZ,hrow⟩ := decay_rows δ hδ
  let C := C0*Z
  have hC : 1≤C := one_le_mul_of_one_le_of_one_le hC0 hZ
  refine ⟨r,hr,θ,δ,C,hθ,hδ,hC,?_⟩
  dsimp only
  intro T hT m y
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let wn := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let W : ℝ := wn
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let cn := preferredPos T (μ : Measure ℝᵒᵈ) b d
  let c : ℝ := cn
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hWn := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
  have hW1 : 1≤W := by unfold W wn;exact_mod_cast (show 1≤timeWidth T (μ : Measure ℝᵒᵈ) b d K by omega)
  have hW : 0<W := by linarith
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hc : 0≤c ∧ c≤T := ⟨by unfold c;positivity,by unfold c cn;exact_mod_cast preferredPos_le T (μ : Measure ℝᵒᵈ) b d⟩
  let B : Finset ℤ := Finset.Icc (-(m*T:ℤ)-1) ((m*T:ℤ)+1)
  -- Padding is deterministic and may grow with m; no probability estimate depends on it.
  let S : ℕ := (8*r^2+3+m*T)*wn+2*T
  let N : ℕ := S+3*(m*T)+(m*T+2+16*r^2)*wn+3*T
  have hpad : S+2*(m*T)≤N := by unfold N;omega
  let a := Seg.make N 0 S (m*T) y.val (by omega) (by omega) (Nat.le_of_lt_succ y.isLt)
  let V := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  let U := Measure.infinitePi (fun _ : Site (m*T) => (μ : Measure ℝᵒᵈ))
  let F (ω : Site N → ℝᵒᵈ) := Real.exp (θ*(Seg.score a ω b d/A))
  let M := actualMatrix N T W c (S:ℝ) b d θ A
  let j := cutBin W c S m (S+y.val)
  have hj : j∈B := cutBin_mem W c S m T m (S+y.val) hW1 hc le_rfl
    ⟨by omega,by have := y.isLt;omega⟩
  have hid : j=⌊((y.val:ℝ)-(m:ℝ)*c)/W⌋ := by unfold j cutBin; push_cast; congr 1;ring
  have hP : ∀ ω,F ω≤kernelChain B (fun n i j => M n i j ω) m j 0 := by
    intro ω
    obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
    have hs : Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) := hp
    have H := actual_path_kernel_bound N T m hT W c b d θ A hW hθ.le hA a rfl rfl hpad p ω B
      (by
        intro n hn
        apply cutBin_mem W c S m T n _ hW1 hc hn
        have hv := vertex_x_le_time p (n*T) (by change n*T≤m*T;exact Nat.mul_le_mul_right T hn)
        have ht := Nat.mul_le_mul_right T hn
        change S≤S+(vertex p (n*T)).2.val ∧ S+(vertex p (n*T)).2.val≤S+m*T
        omega)
    rw [←hs] at H
    change F ω≤kernelChain B (fun n i j => M n i j ω) m j 0 at H
    exact H
  have hiF : Integrable F V := by
    have hpres := @Seg.env_law N a (μ : Measure ℝᵒᵈ) hd
    exact hpres.integrable_comp_of_integrable (@endpoint_exp_integrable (m*T) y (μ : Measure ℝᵒᵈ) hd hμ' b d θ A hθ.le hA)
  have ⟨hiE,hE⟩ := @actualKernel_expectation N T W c S b d θ A (μ : Measure ℝᵒᵈ) hd hμ' hθ.le hA B m j 0
  have hle := integral_mono hiF hiE hP
  let Q (n : ℕ) (i j : ℤ) := ∫ ω,M n i j ω ∂V
  change (∫ ω,kernelChain B (fun n i j => M n i j ω) m j 0 ∂V)=kernelChain B Q m j 0 at hE
  change (∫ ω,F ω ∂V)≤(∫ ω,kernelChain B (fun n i j => M n i j ω) m j 0 ∂V) at hle
  rw [hE] at hle
  have hQ (n : ℕ) (i j : ℤ) : 0≤Q n i j :=
    integral_nonneg fun ω => actualMatrix_nonneg N T W c S b d θ A n i j ω
  have hdec (n : ℕ) (hn : n<m) (i : ℤ) (hi : i∈B) (j : ℤ) (hj' : j∈B) :
      Q n i j≤C0*decay (2*δ) i j := by
    have ht : n*T≤N := by have := Nat.mul_le_mul_right T hn.le;omega
    have hM := @actualMatrix_moment_translate N T W c S b d θ A (μ : Measure ℝᵒᵈ) hd hμ' hθ.le hA n i j ht
    have ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj'
    have hjlor : -(m:ℝ)*T-1≤(j:ℝ) := by
      have h : -(m*T:ℤ)-1≤j := hjlo
      have h' : -(m:ℤ)*(T:ℤ)-1≤j := by nlinarith only [h]
      exact_mod_cast h' 
    have hjhir : (j:ℝ)≤(m:ℝ)*T+1 := by exact_mod_cast hjhi
    have hnT : (n:ℝ)*T≤(m:ℝ)*T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by positivity)
    have hnc : (n:ℝ)*c≤(m:ℝ)*T :=
      (mul_le_mul_of_nonneg_left hc.2 (by positivity)).trans hnT
    have hs : (S:ℝ)=(8*(r:ℝ)^2+3+(m:ℝ)*T)*W+2*T := by unfold S W;push_cast;ring
    have hN : (N:ℝ)=S+3*(m:ℝ)*T+((m:ℝ)*T+2+16*(r:ℝ)^2)*W+3*T := by unfold N W;push_cast;ring
    have hlo : 8*(r:ℝ)^2*W+2*W+2*T≤S+(n:ℝ)*c+(j:ℝ)*W := by
      rw [hs]
      nlinarith only [mul_le_mul_of_nonneg_right hjlor hW.le,mul_nonneg (show 0≤(n:ℝ) by positivity) hc.1]
    have hhi : S+(n:ℝ)*c+(j:ℝ)*W+W≤(N-n*T:ℕ)-3*(T:ℝ)-16*(r:ℝ)^2*W := by
      rw [Nat.cast_sub ht,hN]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hjhir hW.le,hnT,hnc,show 0≤(m:ℝ)*T by positivity]
    have H := hbin (N-n*T) T hT (S+(n:ℝ)*c) j i hlo hhi
    have he : decay (2*δ) j i=decay (2*δ) i j := by unfold decay;rw [abs_sub_comm]
    rw [he] at H
    exact hM.trans H
  have hk := kernelChain_bound_local δ C0 Z hδ.le (by linarith) (by linarith) B Q hQ (hrow B) m hdec m le_rfl j 0 hj
  have hfinal := hle.trans hk
  have hpres := @Seg.env_law N a (μ : Measure ℝᵒᵈ) hd
  have hmeas : Measurable (fun ω : Site (m*T) → ℝᵒᵈ => Real.exp (θ*(endpointScore y ω b d/A))) :=
    (measurable_const.mul ((endpoint_score_measurable y b d).div_const A)).exp
  have hm := integral_map_of_stronglyMeasurable (μ := V) hpres.measurable hmeas.stronglyMeasurable
  have hmap : Measure.map (Seg.env a) V=U := hpres.map_eq
  have hm' : (∫ ω,Real.exp (θ*(endpointScore y ω b d/A)) ∂U)=(∫ ω,F ω ∂V) := by
    calc
      _ = (∫ ω : Site (m*T) → ℝᵒᵈ,Real.exp (θ*(endpointScore y ω b d/A)) ∂Measure.map (Seg.env a) V) :=
        congrArg (fun Q : Measure (Site (m*T) → ℝᵒᵈ) => ∫ ω,Real.exp (θ*(endpointScore y ω b d/A)) ∂Q) hmap.symm
      _ = _ := hm
  change (∫ ω,Real.exp (θ*(endpointScore y ω b d/A)) ∂U)≤C^m*decay δ ⌊((y.val:ℝ)-(m:ℝ)*c)/W⌋ 0
  rw [hm',←hid]
  exact hfinal

#print axioms conditionB_longEndpoint_moment
end KpzJumpAudit.FiniteLPP
