"""Specialize the validated W40/W93 geometric rule set to Paulo Geyer's H2 in PR 168663."""
import importlib.util
from pathlib import Path
import hashlib

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H2"
PINS = ((6,7,8,True),(6,7,9,True),(6,8,9,False),(7,8,9,False),
        (4,5,6,True),(9,10,11,False),(11,12,13,True),(2,3,4,False))

def instance(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != '03887dac4c514fde7831823732ecca023a97be2a55798d82d11fc65610de8da8':
        raise ValueError('Expected canonical W126 geometric encoder')
    spec=importlib.util.spec_from_file_location('w246_base_rules',path)
    base=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    base.FIXED=PINS
    variables,rows=base.instance()
    assert len(variables)==1040 and len(rows)==35752
    assert [rule for rule,_ in rows[-8:]]==[('unit',*pin) for pin in PINS]
    return variables, rows
