"""Assemble the checked research modules into one independently checkable file."""
from pathlib import Path
root=Path(__file__).parent
header='''import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Tactic

/-!
# A cubic-potential density subcase of Erdos 128

This file proves the sparse-half conclusion for every triangle-free graph with
edge density at most (14163 - sqrt(33159529))/89920, approximately 0.09346718.
It does NOT prove the full sparse-half conjecture or claim the cash prize.
Mathematical novelty and priority have not been established.

The independent-neighborhood induction generalizes the proof of @iskamag in
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10355
(commit 09fefbae5281b39bbb8a0f193b4856677bc5db02).
The cubic/quadratic potential, exact Bernstein certificates, rescaling argument,
and final degree-moment bound were developed in this research workspace.

Only the merged R2 reduction is imported. All additional ingredients are proved
below; there are no imports of pending submissions or temporary research modules.
The final declarations print their full axiom closures.
-/
'''
parts=[]
for name in ['CubicPotentialAlgebra.lean','AbstractPotential.lean','CubicPotentialBridge.lean','CubicDensity.lean']:
 s=(root/name).read_text()
 s='\n'.join(line for line in s.splitlines() if not line.startswith('import ') and (name=='CubicDensity.lean' or not line.startswith('#print axioms')))
 s=s.replace('/-!','/-')
 parts.append(s.strip())
(root/'Erdos128CubicDensityCertificate.lean').write_text(header+'\n\n'.join(parts)+'\n')
