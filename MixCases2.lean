module

public import MixRoster

/-
Coverage and evaluation for a group of prefixes.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old2 : Moments.Sharp.next plan ⟨false,false,minus⟩ = true := by decide +kernel
theorem run2w1 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run2w2 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run2w3 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run2w4 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run2w5 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run2w6 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run2w7 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run2w8 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run2w9 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run2w10 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run2w11 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run2w12 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run2w13 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run2w14 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run2w15 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run2w16 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run2w17 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run2w18 : overFrame (compact plan guide reply) ⟨false,false,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests2 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,false,minus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run2w1
  · exact run2w2
  · exact run2w3
  · exact run2w4
  · exact run2w5
  · exact run2w6
  · exact run2w7
  · exact run2w8
  · exact run2w9
  · exact run2w10
  · exact run2w11
  · exact run2w12
  · exact run2w13
  · exact run2w14
  · exact run2w15
  · exact run2w16
  · exact run2w17
  · exact run2w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old5 : Moments.Sharp.next plan ⟨false,true,minus⟩ = true := by decide +kernel
theorem run5w1 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run5w2 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run5w3 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run5w4 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run5w5 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run5w6 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run5w7 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run5w8 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run5w9 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run5w10 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run5w11 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run5w12 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run5w13 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run5w14 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run5w15 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run5w16 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run5w17 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run5w18 : overFrame (compact plan guide reply) ⟨false,true,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests5 (j : Leaf) : overFrame (compact plan guide reply) ⟨false,true,minus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run5w1
  · exact run5w2
  · exact run5w3
  · exact run5w4
  · exact run5w5
  · exact run5w6
  · exact run5w7
  · exact run5w8
  · exact run5w9
  · exact run5w10
  · exact run5w11
  · exact run5w12
  · exact run5w13
  · exact run5w14
  · exact run5w15
  · exact run5w16
  · exact run5w17
  · exact run5w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old8 : Moments.Sharp.next plan ⟨true,false,minus⟩ = true := by decide +kernel
theorem run8w1 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run8w2 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run8w3 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run8w4 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run8w5 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run8w6 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run8w7 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run8w8 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run8w9 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run8w10 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run8w11 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run8w12 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run8w13 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run8w14 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run8w15 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run8w16 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run8w17 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run8w18 : overFrame (compact plan guide reply) ⟨true,false,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests8 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,false,minus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run8w1
  · exact run8w2
  · exact run8w3
  · exact run8w4
  · exact run8w5
  · exact run8w6
  · exact run8w7
  · exact run8w8
  · exact run8w9
  · exact run8w10
  · exact run8w11
  · exact run8w12
  · exact run8w13
  · exact run8w14
  · exact run8w15
  · exact run8w16
  · exact run8w17
  · exact run8w18
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem old11 : Moments.Sharp.next plan ⟨true,true,minus⟩ = true := by decide +kernel
theorem run11w1 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem run11w2 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem run11w3 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem run11w4 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem run11w5 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem run11w6 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem run11w7 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem run11w8 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem run11w9 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem run11w10 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem run11w11 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem run11w12 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem run11w13 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem run11w14 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem run11w15 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem run11w16 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem run11w17 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem run11w18 : overFrame (compact plan guide reply) ⟨true,true,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem tests11 (j : Leaf) : overFrame (compact plan guide reply) ⟨true,true,minus⟩ j = true := by
  obtain ⟨r,b,d⟩ := j
  cases r <;> cases b <;> cases d
  · exact run11w1
  · exact run11w2
  · exact run11w3
  · exact run11w4
  · exact run11w5
  · exact run11w6
  · exact run11w7
  · exact run11w8
  · exact run11w9
  · exact run11w10
  · exact run11w11
  · exact run11w12
  · exact run11w13
  · exact run11w14
  · exact run11w15
  · exact run11w16
  · exact run11w17
  · exact run11w18
end Moments.Sharp.Table

end
