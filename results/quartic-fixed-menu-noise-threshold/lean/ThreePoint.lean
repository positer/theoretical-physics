import ThreePointBridge
noncomputable section
open Set SACQHardware SACQTwoRead SACQTwoRead.ZLocal SACQTwoRead.ZLocal.Menu SACQTwoRead.FiniteNoise
open FiniteMenuPhase.ThreePointBridge
namespace FiniteMenuPhase.ThreePoint

abbrev v : ℝ := 253/1000
abbrev e : ℝ := 87914694500000000/133165157503793247
abbrev r : ℝ := 1230805723/84809006028
abbrev bv : ℝ := 15/8
abbrev a : ℝ := 3/4
abbrev L : ℝ := -(3/100)
abbrev M : ℝ := 1046/10000
abbrev N : ℝ := 13076/100000
abbrev T₀ : ℝ := 269194277/2000000000
def line (u t : ℝ) := (1-2*u^2-3*u^4+4*u*t)/K u
def probe0 : Probe := probe (4/25) (by norm_num) (by norm_num)
def probe1 : Probe := probe (6/25) (by norm_num) (by norm_num)
def probe2 : Probe := probe v (by norm_num) (by norm_num)
def menu : Fin 3 → Probe := ![probe0,probe1,probe2]
def gate (m y : ℝ) := 16*r*((bv-m)^2*y^2-e^2)-e*y

theorem constants : eps v = e ∧ rad v = r ∧ T v=T₀ := by
  norm_num [eps,rad,h,D,T,chord,v,e,r,T₀]

theorem slopeLine (u m : ℝ) (hl : 0≤u) (hr : u≤2/5) :
    slope (probe u hl hr) m=line u m := by
  rw [tangentAt]; unfold line U; ring

theorem radius_gate {m d y:ℝ} (hh : 0≤d) (h0 : 0<y) (upper : d*y≤e)
    (hg : 0≤gate m y) (il : I (m-d)) (ir : I (m+d)) : chord m d≤r := by
  have den := chordPosDen il ir
  have sq := pow_le_pow_left₀ (mul_nonneg hh h0.le) upper 2
  have rp : 0≤16*r := by norm_num [r]
  have u1 := mul_le_mul_of_nonneg_left sq rp
  have u2 := mul_le_mul_of_nonneg_right upper h0.le
  unfold gate bv at hg
  unfold chord
  apply (div_le_iff₀ (mul_pos (by norm_num) den)).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos h0)).mp
  linear_combination hg + u1 + u2

theorem radius_geom {m d c:ℝ} (hh : 0≤d) (hc : d≤c)
    (hg : c≤16*r*((bv-m)^2-c^2)) (il : I (m-d)) (ir : I (m+d)) : chord m d≤r := by
  have sq := pow_le_pow_left₀ hh hc 2
  have h' := mul_le_mul_of_nonneg_left sq (show 0≤16*r by norm_num [r])
  unfold chord
  apply (div_le_iff₀ (mul_pos (by norm_num) (chordPosDen il ir))).mpr
  unfold bv at hg; linear_combination hc + hg + h'

theorem region0 {t:ℝ} (hl : L≤t) (hr : t≤M) : 0≤gate t (line (4/25) t) := by
  have l0 := sub_nonneg.mpr hl
  have r0 := sub_nonneg.mpr hr
  have eq : gate t (line (4/25) t) = (284827552975985056027225348496564397118584191106332163363695144653320312500000000/2656670409425008249520055717912169517759324774222796430173052830556708197469389:ℝ)*(t-L)^0*(M-t)^4+(941562585755198208845668161313776506450552927820297208726406097412109375000000000/2656670409425008249520055717912169517759324774222796430173052830556708197469389:ℝ)*(t-L)^1*(M-t)^3+(345815746079204984740174981759134082528053549974625108045339584350585937500000000/885556803141669416506685239304056505919774924740932143391017610185569399156463:ℝ)*(t-L)^2*(M-t)^2+(387710707972225090911474577934893302161484008314537075471878051757812500000000000/2656670409425008249520055717912169517759324774222796430173052830556708197469389:ℝ)*(t-L)^3*(M-t)^1+(7265329310494030767259655455438771763410385603366590595245361328125000000000000/2656670409425008249520055717912169517759324774222796430173052830556708197469389:ℝ)*(t-L)^4*(M-t)^0 := by
    unfold gate line K bv e r L M; norm_num; ring
  rw [eq]; positivity
theorem region1 {t:ℝ} (hl : M≤t) (hr : t≤N) : 0≤gate t (line (6/25) t) := by
  have l0 := sub_nonneg.mpr hl
  have r0 := sub_nonneg.mpr hr
  have eq : gate t (line (6/25) t) = (9337652602659489287810491860280437259914156364260392831400036811828613281250000000000/4895012142010890043684792980506810525254486192014655287712016902341121203497746269:ℝ)*(t-M)^0*(N-t)^4+(33441681484677077581368788887491912683766701672184142700192332267761230468750000000000/4895012142010890043684792980506810525254486192014655287712016902341121203497746269:ℝ)*(t-M)^1*(N-t)^3+(13003589068225406889418958396221443271479343030530159745410531759262084960937500000000/1631670714003630014561597660168936841751495397338218429237338967447040401165915423:ℝ)*(t-M)^2*(N-t)^2+(14978152855368539985506230272544492712432702045024997800062298774719238281250000000000/4895012142010890043684792980506810525254486192014655287712016902341121203497746269:ℝ)*(t-M)^3*(N-t)^1+(72609803544673599623901635486470485158768475957418191993832588195800781250000000000/4895012142010890043684792980506810525254486192014655287712016902341121203497746269:ℝ)*(t-M)^4*(N-t)^0 := by
    unfold gate line K bv e r M N; norm_num; ring
  rw [eq]; positivity
theorem region2 {t:ℝ} (hl : N≤t) (hr : t≤T₀) : 0≤gate t (line v t) := by
  have l0 := sub_nonneg.mpr hl
  have r0 := sub_nonneg.mpr hr
  have eq : gate t (line v t) = (2884634463804931176530196616726656666544000000000000000000000000000000000000000000000000000000/90753680104271398920712351755027925258661976607411876739389082123315465067694655518422741:ℝ)*(t-N)^0*(T₀-t)^4+(13487356667374874026120706876553648746176000000000000000000000000000000000000000000000000000000/90753680104271398920712351755027925258661976607411876739389082123315465067694655518422741:ℝ)*(t-N)^1*(T₀-t)^3+(18330757032068128671839424670863038000368000000000000000000000000000000000000000000000000000000/90753680104271398920712351755027925258661976607411876739389082123315465067694655518422741:ℝ)*(t-N)^2*(T₀-t)^2+(7759802878286469422042577248000000000000000000000000000000000000000000000000000000/91127041451790977585704645900831886743062471324110458730852057248574593598139:ℝ)*(t-N)^3*(T₀-t)^1 := by
    unfold gate line K bv e r N T₀ v; norm_num; ring
  rw [eq]; positivity

theorem exact_three_menu : minimax menu e = r := by
  refine le_antisymm ((minimax_iff menu (by norm_num [e])).mp ?_) ?_
  · apply (chordCriterion menu (by norm_num [e])).mpr
    intro t it
    let d := reach menu e t
    have hh : 0≤d := reach_nonneg menu (by norm_num [e]) it
    obtain ⟨il,ir,close⟩ := (reach_iff menu (by norm_num [e]) hh).mp (le_refl d)
    have ed := (edge_iff hh).mp ⟨il,ir⟩
    have bound (i : Fin 3) : d*slope (menu i) t ≤ e := by
      have y := close i
      rw [exactSecant,abs_mul,abs_of_nonneg (by linarith : 0≤2*d)] at y
      have f := mul_le_mul_of_nonneg_left (le_abs_self (slope (menu i) t)) hh
      unfold slope at f ⊢; linarith only [y,f]
    by_cases lo : t≤L
    · have ne : t≤0 := le_trans lo (by norm_num [L])
      rw [edge,abs_of_nonpos ne] at ed
      apply radius_geom hh (c:=a+t) (by dsimp [a];linarith) _ il ir
      norm_num [L,a,bv,r] at lo ⊢; nlinarith only [lo]
    by_cases hi : T₀≤t
    · have po : 0≤t := le_trans (by norm_num [T₀]) hi
      rw [edge,abs_of_nonneg po] at ed
      apply radius_geom hh ed _ il ir
      norm_num [T₀,bv,r] at hi ⊢; nlinarith only [hi]
    by_cases md : t≤M
    · have u := bound 0
      change d*slope probe0 t≤e at u; unfold probe0 at u; rw [slopeLine] at u
      apply radius_gate hh _ u (region0 (le_of_not_ge lo) md) il ir
      norm_num [line,K,L] at lo ⊢; linarith
    by_cases nd : t≤N
    · have u := bound 1
      change d*slope probe1 t≤e at u; unfold probe1 at u; rw [slopeLine] at u
      apply radius_gate hh _ u (region1 (le_of_not_ge md) nd) il ir
      norm_num [line,K,M] at md ⊢; linarith
    · have u := bound 2
      change d*slope probe2 t≤e at u; unfold probe2 at u; rw [slopeLine] at u
      apply radius_gate hh _ u (region2 (le_of_not_ge nd) (le_of_not_ge hi)) il ir
      norm_num [line,K,N,v] at nd ⊢; linarith
  · rw [←constants.1,←constants.2.1]; exact edge_lower menu (by constructor <;> norm_num [v,lo,hi])

theorem exact_all : minimax (id:Probe→Probe) e=r := by
  refine le_antisymm ?_ ?_
  · apply (minimax_iff id (by norm_num [e])).mp
    obtain ⟨f,hf⟩ := (minimax_iff menu (by norm_num [e])).mpr exact_three_menu.le
    exact ⟨fun y => f (fun i => y (menu i)),fun s hs y hy => hf s hs _ (fun i => hy (menu i))⟩
  · rw [←constants.1,←constants.2.1]; exact edge_lower id (by constructor <;> norm_num [v,lo,hi])

#print axioms exact_three_menu
#print axioms exact_all
end FiniteMenuPhase.ThreePoint
