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

theorem tips2 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,gap⟩ = true := by decide +kernel
def tag2 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,gap⟩,tips2⟩
theorem tips14 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag14 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,plus,gap⟩,gap⟩,tips14⟩
theorem tips26 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag26 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,plus⟩,gap⟩,tips26⟩
theorem tips38 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag38 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,plus⟩,tips38⟩
theorem tips50 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag50 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,plus⟩,tips50⟩
theorem tips62 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag62 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,gap⟩,tips62⟩
theorem tips74 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag74 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,gap⟩,tips74⟩
theorem tips86 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag86 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,plus⟩,tips86⟩
theorem tips98 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag98 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,minus⟩,tips98⟩
theorem tips110 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag110 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,minus⟩,tips110⟩
theorem tips122 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag122 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,gap⟩,tips122⟩
theorem tips134 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag134 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips134⟩
theorem tips146 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag146 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩,tips146⟩
theorem tips158 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag158 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩,tips158⟩
theorem tips170 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag170 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩,tips170⟩
theorem tips182 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag182 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩,tips182⟩
theorem tips194 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag194 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩,tips194⟩
theorem tips206 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag206 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩,tips206⟩
theorem tips218 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag218 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩,tips218⟩
theorem tips230 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag230 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩,tips230⟩
theorem tips242 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag242 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩,tips242⟩
theorem tips254 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def tag254 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,gap⟩,tips254⟩
theorem tips266 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag266 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩,tips266⟩
theorem tips278 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag278 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩,tips278⟩
theorem tips290 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag290 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩,tips290⟩
theorem tips302 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag302 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩,tips302⟩
theorem tips314 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag314 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips314⟩
theorem tips326 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag326 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩,tips326⟩
theorem tips338 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag338 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩,tips338⟩
theorem tips350 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag350 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩,tips350⟩
theorem tips362 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def tag362 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,plus⟩,tips362⟩
theorem tips374 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag374 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips374⟩
theorem tips386 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag386 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips386⟩
theorem tips398 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag398 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩,tips398⟩
theorem tips410 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag410 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩,tips410⟩
theorem tips422 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag422 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩,tips422⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips5 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,plus⟩ = true := by decide +kernel
def tag5 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,plus⟩,tips5⟩
theorem tips17 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag17 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,gap⟩,tips17⟩
theorem tips29 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag29 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩,tips29⟩
theorem tips41 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag41 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,minus⟩,tips41⟩
theorem tips53 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag53 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,minus⟩,tips53⟩
theorem tips65 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag65 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips65⟩
theorem tips77 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag77 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,gap⟩,tips77⟩
theorem tips89 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag89 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩,tips89⟩
theorem tips101 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag101 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,minus⟩,tips101⟩
theorem tips113 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag113 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,minus⟩,tips113⟩
theorem tips125 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag125 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,plus⟩,tips125⟩
theorem tips137 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag137 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩,tips137⟩
theorem tips149 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag149 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩,tips149⟩
theorem tips161 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag161 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩,tips161⟩
theorem tips173 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag173 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩,tips173⟩
theorem tips185 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag185 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩,tips185⟩
theorem tips197 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag197 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩,tips197⟩
theorem tips209 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag209 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩,tips209⟩
theorem tips221 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag221 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips221⟩
theorem tips233 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag233 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩,tips233⟩
theorem tips245 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def tag245 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩,tips245⟩
theorem tips257 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag257 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩,tips257⟩
theorem tips269 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag269 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩,tips269⟩
theorem tips281 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag281 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩,tips281⟩
theorem tips293 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag293 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩,tips293⟩
theorem tips305 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag305 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩,tips305⟩
theorem tips317 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag317 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩,tips317⟩
theorem tips329 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag329 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩,tips329⟩
theorem tips341 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag341 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩,tips341⟩
theorem tips353 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def tag353 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩,tips353⟩
theorem tips365 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag365 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩,tips365⟩
theorem tips377 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag377 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩,tips377⟩
theorem tips389 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def tag389 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩,tips389⟩
theorem tips401 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag401 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩,tips401⟩
theorem tips413 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag413 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩,tips413⟩
theorem tips425 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag425 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩,tips425⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips8 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag8 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,plus⟩,tips8⟩
theorem tips20 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag20 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,plus⟩,tips20⟩
theorem tips32 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag32 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩,tips32⟩
theorem tips44 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag44 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,minus⟩,tips44⟩
theorem tips56 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag56 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,gap⟩,tips56⟩
theorem tips68 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag68 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,minus⟩,tips68⟩
theorem tips80 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag80 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,gap⟩,tips80⟩
theorem tips92 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag92 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,minus⟩,tips92⟩
theorem tips104 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag104 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,minus⟩,tips104⟩
theorem tips116 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag116 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,gap⟩,tips116⟩
theorem tips128 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag128 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩,tips128⟩
theorem tips140 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag140 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩,tips140⟩
theorem tips152 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag152 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩,tips152⟩
theorem tips164 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def tag164 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩,tips164⟩
theorem tips176 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag176 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩,tips176⟩
theorem tips188 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag188 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩,tips188⟩
theorem tips200 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag200 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩,tips200⟩
theorem tips212 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag212 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩,tips212⟩
theorem tips224 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag224 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩,tips224⟩
theorem tips236 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag236 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩,tips236⟩
theorem tips248 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag248 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩,tips248⟩
theorem tips260 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag260 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩,tips260⟩
theorem tips272 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag272 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩,tips272⟩
theorem tips284 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag284 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩,tips284⟩
theorem tips296 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag296 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩,tips296⟩
theorem tips308 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag308 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩,tips308⟩
theorem tips320 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag320 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩,tips320⟩
theorem tips332 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag332 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩,tips332⟩
theorem tips344 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def tag344 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩,tips344⟩
theorem tips356 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def tag356 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩,tips356⟩
theorem tips368 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag368 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩,tips368⟩
theorem tips380 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag380 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,gap⟩,tips380⟩
theorem tips392 : inspect plan guide ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag392 : Option (Slip plan guide) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩,tips392⟩
theorem tips404 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag404 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩,tips404⟩
theorem tips416 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag416 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips416⟩
end Moments.Sharp.Table

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem tips11 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag11 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,plus⟩,tips11⟩
theorem tips23 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag23 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,minus⟩,tips23⟩
theorem tips35 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def tag35 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,plus⟩,tips35⟩
theorem tips47 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def tag47 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,gap⟩,tips47⟩
theorem tips59 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def tag59 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,minus⟩,tips59⟩
theorem tips71 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def tag71 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,minus⟩,tips71⟩
theorem tips83 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag83 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,plus⟩,tips83⟩
theorem tips95 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def tag95 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,minus⟩,tips95⟩
theorem tips107 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def tag107 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,minus⟩,tips107⟩
theorem tips119 : inspect plan guide ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag119 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,gap⟩,tips119⟩
theorem tips131 : inspect plan guide ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def tag131 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩,tips131⟩
theorem tips143 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def tag143 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩,tips143⟩
theorem tips155 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag155 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩,tips155⟩
theorem tips167 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag167 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩,tips167⟩
theorem tips179 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag179 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩,tips179⟩
theorem tips191 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def tag191 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩,tips191⟩
theorem tips203 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag203 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩,tips203⟩
theorem tips215 : inspect plan guide ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag215 : Option (Slip plan guide) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩,tips215⟩
theorem tips227 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag227 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩,tips227⟩
theorem tips239 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def tag239 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩,tips239⟩
theorem tips251 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag251 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩,tips251⟩
theorem tips263 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag263 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩,tips263⟩
theorem tips275 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def tag275 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩,tips275⟩
theorem tips287 : inspect plan guide ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag287 : Option (Slip plan guide) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩,tips287⟩
theorem tips299 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag299 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩,tips299⟩
theorem tips311 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def tag311 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩,tips311⟩
theorem tips323 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag323 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩,tips323⟩
theorem tips335 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag335 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩,tips335⟩
theorem tips347 : inspect plan guide ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def tag347 : Option (Slip plan guide) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩,tips347⟩
theorem tips359 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag359 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩,tips359⟩
theorem tips371 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def tag371 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,plus⟩,tips371⟩
theorem tips383 : inspect plan guide ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def tag383 : Option (Slip plan guide) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩,tips383⟩
theorem tips395 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def tag395 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩,tips395⟩
theorem tips407 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def tag407 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩,tips407⟩
theorem tips419 : inspect plan guide ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def tag419 : Option (Slip plan guide) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩,tips419⟩
end Moments.Sharp.Table

end
