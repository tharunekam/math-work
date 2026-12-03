"""Reusable, explicitly checked resolution lifting of absent interface tiles.

Assumptions about non-tile variables are preserved. The caller is responsible
for certifying the original core and retaining its regional-budget context.
"""
import signed_model as m


class BlockerLifter:
    def __init__(self,model):
        self.model=model
        self.shapes={i:m.baseline.cells(t) for i,t in enumerate(model['tiles'],1)}
        hole_vars=model['cross_holes'] if 'cross_holes' in model else model['holes']
        self.holes_by_var={v:p for p,v in hole_vars.items()}
        self.binary={}
        for i,c in enumerate(model['clauses'],1):
            if len(c)==2:self.binary.setdefault(tuple(sorted(c)),i)

    def lift(self,core,true_vars):
        true=set(true_vars);original={-x for x in core}
        assert all((x>0)==(abs(x) in true) for x in core)
        positives={x for x in core if x>0}
        negative_tiles={-x for x in core if x<0 and -x in self.shapes}
        chosen=true&set(self.shapes)
        holes=true&set(self.holes_by_var)
        hits={}
        for b in sorted(chosen|holes):
            hit={v for v in negative_tiles if self.shapes[b]&self.shapes[v]} if b in self.shapes else {v for v in negative_tiles if self.holes_by_var[b] in self.shapes[v]}
            if hit:hits[b]=hit
        selected=positives&set(hits)
        covered=set().union(*(hits[b] for b in selected)) if selected else set()
        remaining=negative_tiles-covered;extras=[]
        while remaining:
            assert hits,'A false interface tile must have a selected physical blocker.'
            b=max(hits,key=lambda x:(len(hits[x]&remaining),-x))
            assert hits[b]&remaining
            selected.add(b);extras.append(b);remaining-=hits[b]
        for b in reversed(extras):
            other=selected-{b};covered=set().union(*(hits[x] for x in other)) if other else set()
            if negative_tiles<=covered:selected.remove(b)
        current=set(original);steps=[]
        for v in sorted(negative_tiles):
            b=min((b for b in selected if v in hits[b]),key=lambda x:(x not in positives,x))
            point=min(self.shapes[b]&self.shapes[v]) if b in self.shapes else self.holes_by_var[b]
            direct=tuple(sorted([-v,-b]))
            if direct in self.binary:
                ids=[self.binary[direct]];kind='direct-physical-conflict'
                assert set(self.model['clauses'][ids[0]-1])=={-v,-b}
            else:
                assert b in self.holes_by_var
                cv=self.model['covered'][point]
                ids=[self.binary[tuple(sorted([-v,cv]))],self.binary[tuple(sorted([-cv,-b]))]]
                assert set(self.model['clauses'][ids[0]-1])=={-v,cv}
                assert set(self.model['clauses'][ids[1]-1])=={-cv,-b}
                kind='tile-covered-hole-resolution'
            assert v in current and -v not in current and b not in current
            current.remove(v);current.add(-b)
            steps.append(dict(eliminated_positive_tile_literal=v,blocker=b,kind=kind,
                              conflict_cell=point,base_clause_ids=ids,derived_binary_clause=list(direct)))
        assert current==(original-negative_tiles)|{-b for b in selected}
        assert all((lit>0)!=(abs(lit) in true) for lit in current)
        return dict(original_core=list(core),original_clause=sorted(original),lifted_clause=sorted(current),
                    original_size=len(original),lifted_size=len(current),resolution_steps=steps,
                    eliminated_negative_tile_assumptions=len(negative_tiles),
                    retained_other_negative_assumptions=[x for x in core if x<0 and -x not in self.shapes],
                    exact_resolution_chain_checked=True,
                    scope='Consequence of the caller-certified core plus explicit master geometry clauses; all original regional-budget prerequisites remain required.')
