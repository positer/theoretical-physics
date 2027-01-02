import ExactFive
open QStrip QStrip.Cert QStrip.RealSupport SACQ SACQHardware

namespace IndependentCold
noncomputable section
universe u

/-- Infinite as well as finite simultaneous menus, independent bounded perturbations. -/
def canRecover {ι : Type u} (P : ι → QStrip.Probe) (ε r : ℝ) :=
  ∃ f : (ι → ℝ) → ℝ, ∀ s : Two, ok s → ∀ y : ι → ℝ,
    (∀ i, |y i-integral s (P i).eval| ≤ ε) → |f y-holdout 2 s| ≤ r

theorem simultaneous_lower {ι : Type u} (P : ι → QStrip.Probe) (hP : ∀ i,(P i).Admissible)
    {v r : ℝ} (ha : |v|≤2/5) (h0 : 0≤T v) (hb : T v<a)
    (rec : canRecover P (noiseAt v) r) : riskAt v ≤ r := by
  let t := T v
  let d := a-t
  have dp : 0≤d := (sub_pos.mpr hb).le
  have il : I (t-d) := by
    constructor <;> dsimp [t,d,a] at * <;> linarith
  have ir : I (t+d) := by constructor <;> dsimp [t,d,a] <;> linarith
  obtain ⟨s,hs,es⟩ := realize (t-d) il
  obtain ⟨w,hw,ew⟩ := realize (t+d) ir
  let y (i : ι) := ((P i).mean (t+d)+(P i).mean (t-d))/2
  have read (i : ι) : |d * (P i).resp t| ≤ noiseAt v := by
    rw [abs_mul,abs_of_nonneg dp]
    exact mul_le_mul_of_nonneg_left ((attained_absolute ha).2 ⟨P i,hP i,rfl⟩) dp
  obtain ⟨f,hf⟩ := rec
  have p := hf s hs y (fun i => by
    rw [raw_mean _ _ hs,es]
    rw [show y i-(P i).mean (t-d)=d*(P i).resp t by dsimp [y]; linarith [physical_chord (P i) t d]]
    exact read i)
  have q := hf w hw y (fun i => by
    rw [raw_mean _ _ hw,ew]
    rw [show y i-(P i).mean (t+d)= -(d*(P i).resp t) by dsimp [y];linarith [physical_chord (P i) t d],abs_neg]
    exact read i)
  rw [(moments s hs).2.2.2,es] at p
  rw [(moments w hw).2.2.2,ew] at q
  have ident : SACQTwoRead.chord t d = riskAt v := rfl
  have gap := SACQTwoRead.gap t d il ir
  rw [ident] at gap
  linarith [(abs_le.mp p).2,(abs_le.mp q).1]

abbrev Legal := {p : QStrip.Probe // p.Admissible}

theorem all_probe_exact {n} {v : ℝ} (ex : Exact v n) (ha : |v|≤2/5) (h0 : 0≤T v) (hb : T v<a)
    (r : ℝ) : canRecover (fun p : Legal => p.val) (noiseAt v) r ↔ riskAt v ≤ r := by
  constructor
  · exact simultaneous_lower _ (fun p => p.property) ha h0 hb
  · intro hr
    obtain ⟨P,hP,f,h⟩ := ex.1
    exact ⟨fun y => f (fun i => y ⟨P i,hP i⟩),fun s hs y hy =>
      (h s hs _ (fun i => hy ⟨P i,hP i⟩)).trans hr⟩

def Full (v : ℝ) := ∀ r, canRecover (fun p : Legal => p.val) (noiseAt v) r ↔ riskAt v ≤ r

theorem full_five : Full (2501/10000) ∧ Full (159/625) ∧ Full (25447121/100000000) ∧
    Full (254471211239/1000000000000) ∧ Full (25447121123985764803/100000000000000000000) := by
  refine ⟨all_probe_exact QCase2.exact_count ?_ ?_ ?_,all_probe_exact QCase4.exact_count ?_ ?_ ?_,
          all_probe_exact QCase8.exact_count ?_ ?_ ?_,all_probe_exact QCase10.exact_count ?_ ?_ ?_,
          all_probe_exact QCase18.exact_count ?_ ?_ ?_⟩ <;> norm_num [T,a]
#print axioms simultaneous_lower
#print axioms all_probe_exact
#print axioms full_five
end
end IndependentCold
