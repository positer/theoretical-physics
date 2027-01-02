import Case2
import Case4
import Case8
import Case10
import Case18
open QStrip.Cert
namespace QStrip.Five
/-- Each component is a three-part assertion about the original two-atom
probability laws, real bounded quartic observables, arbitrary scalar decoder
and coordinatewise closed error boxes; see the definition of Exact. -/
theorem exact_five :
    Exact (2501/10000) 2 ∧ Exact (159/625) 4 ∧ Exact (25447121/100000000) 8 ∧
    Exact (254471211239/1000000000000) 10 ∧
    Exact (25447121123985764803/100000000000000000000) 18 :=
  ⟨QCase2.exact_count,QCase4.exact_count,QCase8.exact_count,QCase10.exact_count,QCase18.exact_count⟩
#print axioms exact_five
end QStrip.Five
