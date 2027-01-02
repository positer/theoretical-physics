import ExactFive

open SACQHardware QStrip.RealSupport SACQTwoRead.FiniteNoise
namespace QStrip.Universal
open QStrip.Cert
noncomputable section

/-- An optimum using only n physical probes is also attainable when all probes are measured,
since an admissible decoder can discard coordinates. -/
theorem feasible_all_of_finite {v : ℝ} {n : ℕ} (h : Exact v n) :
    feasibleFor (id : SACQTwoRead.Probe → _) (noiseAt v) (riskAt v) := by
  obtain ⟨P,hp,f,hf⟩ := h.1
  use fun y => f fun i => y (packed (P i) (hp i))
  intro s hs y hy
  exact hf s hs _ (fun i => hy (packed (P i) (hp i)))

/-- The *same* original common two-atom chord excludes every smaller radius for
an arbitrary probe index type, not only each finite subfamily. -/
theorem lower_any_index {ι : Type*} (P : ι → SACQTwoRead.Probe) {v r : ℝ}
    (hu : |v| ≤ 2/5) (hm : 0 ≤ T v) (hb : T v < a)
    (h : feasibleFor P (noiseAt v) r) : riskAt v ≤ r := by
  let m := T v
  let d := a-m
  have hd : 0≤d := sub_nonneg.mpr hb.le
  have il : I (m-d) := by
    change -a≤T v-(a-T v) ∧ T v-(a-T v)≤a
    constructor <;> linarith only [hm,hb]
  have ir : I (m+d) := by
    change -a≤T v+(a-T v) ∧ T v+(a-T v)≤a
    constructor <;> norm_num [a]
  have c : closeFor P (noiseAt v) (m-d) (m+d) := by
    intro i
    let p : QStrip.Probe := ⟨(P i).c, (P i).d, (P i).e, (P i).B, (P i).A⟩
    have cone : p.Admissible := (P i).legal
    have hh : |p.resp m| ≤ D v := (attained_absolute hu).2 ⟨p,cone,rfl⟩
    rw [SACQTwoRead.exactSecant, abs_mul, abs_of_nonneg (show 0≤2*d by positivity)]
    change 2*d*|p.resp m| ≤ 2*(d*D v)
    linarith only [mul_le_mul_of_nonneg_left hh hd]
  have bound := (abs_le.mp ((menuPairs P _ _).1 h (m-d) (m+d) il ir c)).2
  have gv := SACQTwoRead.gap m d il ir
  change (SACQHardware.rfun (m+d)-SACQHardware.rfun (m-d))/2=riskAt v at gv
  linarith only [gv,bound]

theorem all_probe_risk {v : ℝ} {n : ℕ} (hu : |v|≤2/5) (hm : 0≤T v)
    (hb : T v<a) (h : Exact v n) :
    minimax (id : SACQTwoRead.Probe → _) (noiseAt v)=riskAt v := by
  have he : 0≤noiseAt v := mul_nonneg (sub_nonneg.mpr hb.le) (positive hu).2.2.1.le
  exact le_antisymm ((minimax_iff id he).1 (feasible_all_of_finite h))
    (lower_any_index id hu hm hb ((minimax_iff id he).2 le_rfl))

def Complete (v : ℝ) (n : ℕ) :=
  Exact v n ∧ minimax (id : SACQTwoRead.Probe → _) (noiseAt v)=riskAt v

theorem complete_five :
    Complete (2501/10000) 2 ∧ Complete (159/625) 4 ∧ Complete (25447121/100000000) 8 ∧
    Complete (254471211239/1000000000000) 10 ∧
    Complete (25447121123985764803/100000000000000000000) 18 := by
  refine ⟨⟨QCase2.exact_count,?_⟩, ⟨QCase4.exact_count,?_⟩, ⟨QCase8.exact_count,?_⟩,
    ⟨QCase10.exact_count,?_⟩, ⟨QCase18.exact_count,?_⟩⟩
  · exact all_probe_risk (by norm_num) (by norm_num [T]) (by norm_num [T,Cert.a]) QCase2.exact_count
  · exact all_probe_risk (by norm_num) (by norm_num [T]) (by norm_num [T,Cert.a]) QCase4.exact_count
  · exact all_probe_risk (by norm_num) (by norm_num [T]) (by norm_num [T,Cert.a]) QCase8.exact_count
  · exact all_probe_risk (by norm_num) (by norm_num [T]) (by norm_num [T,Cert.a]) QCase10.exact_count
  · exact all_probe_risk (by norm_num) (by norm_num [T]) (by norm_num [T,Cert.a]) QCase18.exact_count

#print axioms feasible_all_of_finite
#print axioms lower_any_index
#print axioms all_probe_risk
#print axioms complete_five
end
end QStrip.Universal
