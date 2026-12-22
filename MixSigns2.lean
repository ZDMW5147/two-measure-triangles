module

public import MixTables

/-
Sign certificates for orbit representatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips3 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag3 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,minus⟩,tips3⟩
theorem tips15 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag15 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,minus,gap⟩,gap⟩,tips15⟩
theorem tips27 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag27 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,plus,gap⟩,minus⟩,tips27⟩
theorem tips39 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag39 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,gap⟩,tips39⟩
theorem tips51 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag51 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,gap⟩,tips51⟩
theorem tips63 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag63 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,plus⟩,tips63⟩
theorem tips75 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag75 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,plus⟩,tips75⟩
theorem tips87 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag87 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,gap⟩,tips87⟩
theorem tips99 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag99 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,gap⟩,tips99⟩
theorem tips111 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag111 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,gap⟩,tips111⟩
theorem tips123 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag123 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,plus⟩,tips123⟩
theorem tips135 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag135 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩,tips135⟩
theorem tips147 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag147 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩,tips147⟩
theorem tips159 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag159 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩,tips159⟩
theorem tips171 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag171 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips171⟩
theorem tips183 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag183 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩,tips183⟩
theorem tips195 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag195 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩,tips195⟩
theorem tips207 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag207 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩,tips207⟩
theorem tips219 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag219 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩,tips219⟩
theorem tips231 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag231 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩,tips231⟩
theorem tips243 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag243 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩,tips243⟩
theorem tips255 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def tag255 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,plus⟩,tips255⟩
theorem tips267 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag267 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩,tips267⟩
theorem tips279 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag279 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩,tips279⟩
theorem tips291 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag291 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩,tips291⟩
theorem tips303 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag303 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips303⟩
theorem tips315 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag315 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩,tips315⟩
theorem tips327 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag327 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩,tips327⟩
theorem tips339 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag339 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips339⟩
theorem tips351 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag351 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩,tips351⟩
theorem tips363 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag363 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩,tips363⟩
theorem tips375 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def tag375 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩,tips375⟩
theorem tips387 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag387 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩,tips387⟩
theorem tips399 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag399 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩,tips399⟩
theorem tips411 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag411 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩,tips411⟩
theorem tips423 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag423 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips423⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips6 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag6 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,minus⟩,tips6⟩
theorem tips18 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag18 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,plus⟩,tips18⟩
theorem tips30 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag30 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,plus⟩,gap⟩,tips30⟩
theorem tips42 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag42 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,gap⟩,tips42⟩
theorem tips54 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag54 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,gap⟩,tips54⟩
theorem tips66 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag66 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,plus⟩,tips66⟩
theorem tips78 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag78 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,plus⟩,tips78⟩
theorem tips90 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag90 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩,tips90⟩
theorem tips102 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag102 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips102⟩
theorem tips114 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag114 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,gap⟩,tips114⟩
theorem tips126 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag126 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,gap⟩,plus⟩,tips126⟩
theorem tips138 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag138 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩,tips138⟩
theorem tips150 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag150 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩,tips150⟩
theorem tips162 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag162 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩,tips162⟩
theorem tips174 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag174 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips174⟩
theorem tips186 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag186 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩,tips186⟩
theorem tips198 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag198 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩,tips198⟩
theorem tips210 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag210 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩,tips210⟩
theorem tips222 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag222 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩,tips222⟩
theorem tips234 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag234 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩,tips234⟩
theorem tips246 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag246 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩,tips246⟩
theorem tips258 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag258 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩,tips258⟩
theorem tips270 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag270 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩,tips270⟩
theorem tips282 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag282 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩,tips282⟩
theorem tips294 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag294 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩,tips294⟩
theorem tips306 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag306 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩,tips306⟩
theorem tips318 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag318 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩,tips318⟩
theorem tips330 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag330 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips330⟩
theorem tips342 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag342 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩,tips342⟩
theorem tips354 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag354 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩,tips354⟩
theorem tips366 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag366 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩,tips366⟩
theorem tips378 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag378 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips378⟩
theorem tips390 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag390 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩,tips390⟩
theorem tips402 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag402 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩,tips402⟩
theorem tips414 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag414 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩,tips414⟩
theorem tips426 : inspect plan guide ⟨⟨true,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag426 : Option (Slip plan guide) := some ⟨⟨⟨true,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips426⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips9 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag9 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,minus⟩,tips9⟩
theorem tips21 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag21 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,plus⟩,plus⟩,tips21⟩
theorem tips33 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag33 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,minus⟩,tips33⟩
theorem tips45 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag45 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,gap⟩,tips45⟩
theorem tips57 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag57 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,plus⟩,tips57⟩
theorem tips69 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag69 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,gap⟩,tips69⟩
theorem tips81 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag81 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,plus⟩,tips81⟩
theorem tips93 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag93 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩,tips93⟩
theorem tips105 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag105 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,gap⟩,tips105⟩
theorem tips117 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag117 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,plus⟩,tips117⟩
theorem tips129 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag129 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩,tips129⟩
theorem tips141 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag141 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩,tips141⟩
theorem tips153 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag153 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips153⟩
theorem tips165 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag165 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩,tips165⟩
theorem tips177 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag177 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,minus⟩,tips177⟩
theorem tips189 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag189 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩,tips189⟩
theorem tips201 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag201 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩,tips201⟩
theorem tips213 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag213 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩,tips213⟩
theorem tips225 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag225 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩,tips225⟩
theorem tips237 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag237 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩,tips237⟩
theorem tips249 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag249 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩,tips249⟩
theorem tips261 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag261 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩,tips261⟩
theorem tips273 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag273 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩,tips273⟩
theorem tips285 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag285 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩,tips285⟩
theorem tips297 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag297 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩,tips297⟩
theorem tips309 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag309 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩,tips309⟩
theorem tips321 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag321 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩,tips321⟩
theorem tips333 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag333 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩,tips333⟩
theorem tips345 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag345 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩,tips345⟩
theorem tips357 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag357 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩,tips357⟩
theorem tips369 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def tag369 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,minus⟩,tips369⟩
theorem tips381 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag381 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,plus⟩,tips381⟩
theorem tips393 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag393 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩,tips393⟩
theorem tips405 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag405 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩,tips405⟩
theorem tips417 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag417 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩,tips417⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips12 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag12 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,gap⟩,tips12⟩
theorem tips24 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag24 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,gap⟩,tips24⟩
theorem tips36 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag36 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,minus⟩,tips36⟩
theorem tips48 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag48 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,plus⟩,tips48⟩
theorem tips60 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag60 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,gap⟩,tips60⟩
theorem tips72 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag72 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,gap⟩,tips72⟩
theorem tips84 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag84 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,minus⟩,tips84⟩
theorem tips96 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag96 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,gap⟩,tips96⟩
theorem tips108 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag108 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,gap⟩,tips108⟩
theorem tips120 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag120 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,plus⟩,tips120⟩
theorem tips132 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag132 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩,tips132⟩
theorem tips144 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag144 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩,tips144⟩
theorem tips156 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag156 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩,tips156⟩
theorem tips168 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag168 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩,tips168⟩
theorem tips180 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag180 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩,tips180⟩
theorem tips192 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag192 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩,tips192⟩
theorem tips204 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag204 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩,tips204⟩
theorem tips216 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag216 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩,tips216⟩
theorem tips228 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag228 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩,tips228⟩
theorem tips240 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag240 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩,tips240⟩
theorem tips252 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag252 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩,tips252⟩
theorem tips264 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag264 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩,tips264⟩
theorem tips276 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag276 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩,tips276⟩
theorem tips288 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag288 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩,tips288⟩
theorem tips300 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag300 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩,tips300⟩
theorem tips312 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag312 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩,tips312⟩
theorem tips324 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag324 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩,tips324⟩
theorem tips336 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag336 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩,tips336⟩
theorem tips348 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag348 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩,tips348⟩
theorem tips360 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def tag360 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,minus⟩,tips360⟩
theorem tips372 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag372 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩,tips372⟩
theorem tips384 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag384 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩,tips384⟩
theorem tips396 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag396 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩,tips396⟩
theorem tips408 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag408 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips408⟩
theorem tips420 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag420 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩,tips420⟩
end Moments.Sharp.Table

end
