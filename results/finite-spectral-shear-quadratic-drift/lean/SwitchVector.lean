import SwitchPhysical
noncomputable section
namespace SwitchLC
open QuadLC PhaseLC RetainedLC SignedLC ClockLC PulseLC
variable {A : Type*}
def detail (P : Device A) (f : Reads) (k : ℤ) (δ : ℝ) :=
  |As f k-P.a|≤δ ∧ |Bs f k-P.b|≤δ ∧ |Ds f k-P.d|≤δ ∧
  Real.sqrt ((As f k-P.a)^2+2*(Bs f k-P.b)^2+(Ds f k-P.d)^2)≤2*δ ∧
  (∀ w : Disp, mag (metric (As f k) (Bs f k) (Ds f k) w - metric P.a P.b P.d w)≤2*δ*mag w) ∧
  |((Us f k)-metric P.a P.b P.d P.h).1|≤δ/(k:ℝ) ∧
  |((Us f k)-metric P.a P.b P.d P.h).2|≤δ/(k:ℝ) ∧
  mag ((Us f k)-metric P.a P.b P.d P.h)≤Real.sqrt 2*δ/(k:ℝ)
theorem geometry_details (P : Device A) (f : Reads) (k : ℤ) (hk : 0<k) (δ : ℝ)
    (err : axesSide k (fun m l c => |f m l c - H P m l c|≤δ)) :
    detail P f k δ := by
  have X : (1,0) ∈ axes := by simp [axes]
  have Y : (0,1) ∈ axes := by simp [axes]
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have AK (m : Mode) (hm : m∈axes) (c : Mode) (hc : c∈axes) :
      |av f k m c-dotDisp c (metric P.a P.b P.d (torVec m))|≤δ := by
    have mx := mid_noise _ _ _ _ _ (err m hm k (by simp) c hc) (err m hm (-k) (by simp) c hc)
    have id : (H P m k c + H P m (-k) c)/2 = dotDisp c (metric P.a P.b P.d (torVec m)) := by
      simp only [H,row,dotDisp,Int.cast_neg]; ring
    simpa only [av,id] using mx
  have DU (c : Mode) (hc : c∈axes) :
      |(f (1,0) (-k) c - f (1,0) k c)/(2*(k:ℝ))-dotDisp c (metric P.a P.b P.d P.h)|≤δ/(k:ℝ) := by
    have D := diff_noise _ _ _ _ _ _ (ne_of_gt hkR)
       (err (1,0) X k (by simp) c hc) (err (1,0) X (-k) (by simp) c hc)
    have id : (H P (1,0) (-k) c-H P (1,0) k c)/(2*(k:ℝ))=dotDisp c (metric P.a P.b P.d P.h) := by
      simp only [H,row,dotDisp,Int.cast_neg]; field_simp; ring
    simpa only [id,abs_of_pos hkR] using D
  have aa : |As f k-P.a|≤δ := by simpa [As,dotDisp,metric,torVec] using AK (1,0) X (1,0) X
  have b1 : |av f k (1,0) (0,1)-P.b|≤δ := by simpa [dotDisp,metric,torVec] using AK (1,0) X (0,1) Y
  have b2 : |av f k (0,1) (1,0)-P.b|≤δ := by simpa [dotDisp,metric,torVec] using AK (0,1) Y (1,0) X
  have bb : |Bs f k-P.b|≤δ := by
    simpa only [Bs,show (P.b+P.b)/2=P.b by ring] using mid_noise _ _ _ _ _ b1 b2
  have dd : |Ds f k-P.d|≤δ := by simpa [Ds,dotDisp,metric,torVec] using AK (0,1) Y (0,1) Y

  have hδ := (abs_nonneg _).trans aa
  have xx : |((Us f k)-(metric P.a P.b P.d P.h)).1| ≤ δ/(k:ℝ) := by simpa [Us,dotDisp] using DU _ X
  have yy : |((Us f k)-(metric P.a P.b P.d P.h)).2| ≤ δ/(k:ℝ) := by simpa [Us,dotDisp] using DU _ Y
  refine ⟨aa,bb,dd,?_,mat_difference _ _ _ _ _ _ _ aa bb dd,xx,yy,xy_error _ _ hkR _ xx yy⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith,?_⟩
  have a2 := (sq_le_sq₀ (abs_nonneg _) hδ).2 aa
  have b2 := (sq_le_sq₀ (abs_nonneg _) hδ).2 bb
  have d2 := (sq_le_sq₀ (abs_nonneg _) hδ).2 dd
  rw [sq_abs] at a2 b2 d2
  linarith only [a2,b2,d2]
theorem physical_details (n : Bool) (P : Device A) (D : QuadLC.Drift) (T : ℝ) (ht : 0<T)
    (k p : ℤ) (hk : 0<k) (hp : 0<p) (hj : 0<P.J) (v η κ ρ : ℝ)
    (he : 0≤η) (hlt : η<v) (hrho : ρ=2*Real.arcsin (η/v)) (Y : Measured)
    (safe : (if n then 30 else 18)*ρ<Real.pi) (hκ : cost n ρ<κ)
    (cal : axesSide k (fun m l c => narrow P l ∧ (∀ j≤4,bg P T j m l ≠ 0) ∧
      (∃ a b d,relLaw D m l c a b d) ∧ bright (actual n P D T p) m l c v ∧
      noise (actual n P D T p) Y m l c η ∧
      |2*T*(p:ℝ)*H P m l c|≤Real.pi/2-κ)) :
    detail P (read n Y T p) k (cost n ρ/(2*T*(p:ℝ))) := by
  apply geometry_details _ _ _ hk _
  intro m hm l hl c hc
  obtain ⟨hn,vis,⟨a,b,d,law⟩,br,no,margin⟩ := cal m hm l hl c hc
  exact measured n P D T ht p hp m l c hj hn vis a b d law Y v η κ he hlt br no ρ hrho safe margin hκ
end SwitchLC
