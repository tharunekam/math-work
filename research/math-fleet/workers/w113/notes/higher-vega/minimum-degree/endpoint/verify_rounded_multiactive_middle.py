from fractions import Fraction as F
import json

e=F(1,110000)
half=F(1,50)
bounds={'two_active':F(1,64)+(F(29,3)+F(1,2))*e,
 'mixture':F(7352922972377,368640000000000)+e/2,
 'passive':F(457,23040)+e/2,'complement':F(2291,115200)+F(5,6)*e,
 'endpoint':F(73373,3686400)+F(4,3)*e,
 'chart_empty':F(31,2048)+e/2,'chart_occupied':F(17,900)+F(227,2)*e}
assert 7*e<F(1,768) and all(v<half for v in bounds.values())
print(json.dumps({'degree_deficit_upper':str(e),'positive_half_energy_margins':
 {k:str(half-v) for k,v in bounds.items()},'maximum_cover_steps':2,
 'original_scalar_projection_commit':'55687eca6f29614f2b23e354036630bde0746ce4'},indent=2,sort_keys=True))
