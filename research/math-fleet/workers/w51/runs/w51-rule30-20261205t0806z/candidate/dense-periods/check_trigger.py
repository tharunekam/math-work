"""Replay the eight-black reset and its sharp witnesses from individual cells."""
import argparse
import json
import re
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument('--verify', type=Path, required=True, help='directory containing the dense reset and trigger sources')
args = p.parse_args()
def phases(i):
    return {6,7} if i==6 else {11,13} if i==10 else {12,13} if i==12 else {(i+1)%15}
def black(i):
    return i<7 or i==13
def cell(x,bit,z):
    row = [bit, *(bool(x & (1<<j)) for j in range(6)), z]
    return sum(int(row[j-1] ^ (row[j] or row[j+1]))<<(j-1) for j in range(1,7))
def mask(source, definition):
    return int(re.search('private def '+definition+r'.*?\(0x([0-9a-f]+) : Nat\)',source)[1],16)
def word(values):
    return sum(1<<x for x in values)
source = (args.verify/'W51DenseTrigger.lean').read_text()
rs, ps = mask(source, 'rowSet'), mask(source,'phaseSet')
table_src = (args.verify/'W51DenseReset.lean').read_text()
primary = int(re.search(r'let table := if mode then 0x[a-f0-9]+ else 0x([a-f0-9]+)',table_src)[1],16)
def mark(i,x):
    return (primary>>(4*(64*i+x)))%16
states = {(i,x) for i in range(15) for x in range(64)}
stages = []
for h in range(9):
    I, X = {i for i,x in states}, {x for i,x in states}
    assert len(I)*len(X)==len(states)
    assert (rs>>(64*h))%2**64 == word(X) and (ps>>(15*h))%2**15 == word(I)
    stages.append({'ticks':h,'states':len(states),'nonpermanent':sum(mark(i,x)>0 for i,x in states)})
    states = {(j,cell(x,black(i),z)) for i,x in states if h==8 or black(i) for j in phases(i) for z in (0,1)}
assert len(states)==45 and all(mark(i,x)==0 for i,x in states)
i,x=0,19
for h in range(8):
    assert black(i)
    j=6 if h==6 else (7 if i==6 else i+1)
    assert j in phases(i)
    x,i=cell(x,True,False),j
assert (i,x)==(7,1) and (black(i) or x&1)!=bool((0x3f7f>>i)&1)
x=37
for _ in range(7):
    x=cell(x,True,False)
assert x==0 and cell(0,False,False)==0
for bit,z in [(False,True),(False,False),(False,False),(True,False),(False,False)]:
    x=cell(x,bit,z)
assert x==37 and mark(0,37)==9
print(json.dumps({'observation':'eight consecutive black center ticks','starting_states':960,'stages':stages,
    'states_at_tick_nine':len(states),'nonpermanent_at_tick_nine':0,'delay_witness_at_tick_eight':[7,1],
    'seven_black_cycle_row':37,'arbitrary_white_hold_row':0,'root_proved':False}, indent=2))
