module
import Sharp

/-! Inspect the economic specifications as well as theorem dependencies. -/
#print Support.Binary.Optimum
#print Support.FourTypes.Safe3
#print Sharp.Fits
#print Sharp.Tight
#print Sharp.SimpleRev
#print Sharp.SimpleTight
example : Support.Classification ℝ := Support.classification
example : Support.Binary.BinaryClaim ℝ := Support.Binary.exact_binary

#check @Support.classification
#print axioms Support.classification
#check @Support.Binary.exact_binary
#print axioms Support.Binary.exact_binary
#check @Support.Binary.universal_binary
#print axioms Support.Binary.universal_binary
#check @Support.Binary.universal_product
#print axioms Support.Binary.universal_product
#check @Support.FourTypes.four_are_necessary
#print axioms Support.FourTypes.four_are_necessary
#check @Sharp.sharp_correlated
#print axioms Sharp.sharp_correlated
#check @Sharp.sharp_independent
#print axioms Sharp.sharp_independent
#check @Sharp.simple_sharp
#print axioms Sharp.simple_sharp
#check @Support.Binary.product_marginals_iff
#print axioms Support.Binary.product_marginals_iff
#check @Support.Binary.fifteen_percent
#print axioms Support.Binary.fifteen_percent
#check @Sharp.correlated_upper
#print axioms Sharp.correlated_upper
#check @Sharp.independent_upper
#print axioms Sharp.independent_upper
#check @Sharp.correlated_witness
#print axioms Sharp.correlated_witness
#check @Sharp.product_witness
#print axioms Sharp.product_witness
#check @Sharp.simple_optimal
#print axioms Sharp.simple_optimal
