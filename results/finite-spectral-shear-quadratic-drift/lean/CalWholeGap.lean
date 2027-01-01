import CalWholeSpectrum
noncomputable section
namespace CalShear
open PhaseLC RetainedLC SignedLC ClockLC PulseLC RawSection
open scoped BigOperators

def base40 (r : ℝ) (m : Mode) (l : ℤ) :=
 if l=0 then expectBase r m l else (12/40:ℂ)*expectBase r m l
theorem diag40 (φ : ℕ→ℝ) (g T d : ℝ) (j : ℕ) (hj : j<5)
  (hT : 0<T) (m : Mode) (l : ℤ) (hl : angular l) :
 bg (whole φ g T (d,d)) T j m l =
   base40 ((j:ℝ)*T*g) m l * cis ((j:ℝ)*T*(l:ℝ)*g*d+(l:ℝ)*φ j) := by
  rw [whole_spectrum _ _ _ _ _ hj hT _ _ hl]
  by_cases hm : ((1,0):Mode)=m ∨ ((0,1):Mode)=m ∨ ((-1,0):Mode)=m ∨ ((0,-1):Mode)=m ∨ ((0,0):Mode)=m
  · rcases hm with hh|hh|hh|hh|hh <;> subst m <;> rcases hl with rfl|rfl|rfl <;>
      norm_num [base40,expectBase,blockSpectrum,Fintype.sum_bool,posB,filter,negc,sgn,dsplit,dotDisp,ax1,ax2,
        star_mul,cstar,Complex.star_def,Complex.conj_ofReal] <;>
      ring_nf <;> try simp only [←cis_add]
    all_goals try ring_nf
    all_goals simp [cis]
  · push_neg at hm
    obtain ⟨h1,h2,h3,h4,h0⟩:=hm
    rcases hl with rfl|rfl|rfl <;>
      norm_num [base40,expectBase,blockSpectrum,Fintype.sum_bool,posB,filter,negc,sgn,dsplit,dotDisp,ax1,ax2,h1,h2,h3,h4,h0]
theorem read40 (φ : ℕ→ℝ) (g T : ℝ) (h : Disp) (j : ℕ) (hj : j<5) (hT : 0<T) :
 bg (whole φ g T h) T j ax2 (-1) =
  (1/40:ℂ)*cis (-(j:ℝ)*T*(g+g*h.2)-φ j) := by
  rw [whole_spectrum _ _ _ _ _ hj hT _ _ (Or.inl rfl)]
  norm_num [blockSpectrum,Fintype.sum_bool,posB,filter,negc,sgn,dsplit,dotDisp,ax1,ax2]
  rw [mul_assoc,←cis_add]; congr 2 <;> ring
end CalShear
