"""Specialize the rooted Lean sources to a supplied priority order."""

from pathlib import Path
import re

from emit_ranked_six import generate


def weighted_names(text):
    text = re.sub(r'\bDescent(?=R|Step|Join|Light|Numeric|Cases|Complete)', 'Ranked', text)
    text = re.sub(r'\bReroot(?=\d)', 'RankedReroot', text)
    return text.replace('RerootCertificates.', 'RankedRerootCertificates.')


def specialize(root, output, order, models):
    """Keep arithmetic unchanged and replace the induction order in geometric descent declarations."""
    rank_module = 'RankedSixOrder'
    rank = 'Erdos132.Coverage.RankedSix.rank'
    if not (output / (rank_module + '.lean')).exists():
        generate(order, output / (rank_module + '.lean'), models)
    old_order = output / f'DescentR{root}.order'
    originals = old_order.read_text().splitlines()
    final = f'DescentComplete{root}'
    discharge = f'DescentLightDischarge{root}'
    for name in [*originals, discharge, final]:
        original = output / (name + '.lean')
        text = original.read_text()
        if name.startswith('Reroot'):
            text = text.replace('public import ProjectionRerootCatalog',
                                f'public import ProjectionRerootCatalog\npublic import {rank_module}')
            check = f'Erdos132.Coverage.ProjectionRankDescent.check {rank}'
            text = text.replace(' : check e', f' : {check} e')
            text = text.replace('entries.all check', f'entries.all ({check})')
        if name in (f'DescentCases{root}', f'DescentStep{root}', final):
            text = text.replace('public import ProjectionReducedFinish',
                                f'public import ProjectionRankFinish\npublic import {rank_module}')
            text = text.replace('Erdos132.Coverage.ProjectionReducedFinish ',
                                'Erdos132.Coverage.ProjectionRankFinish ')
            text = text.replace('ProjectionReducedFinish.step ', f'ProjectionRankFinish.step {rank} ')
            text = text.replace('(reduces ', f'(reduces {rank} ')
            text = text.replace('(retainedOrDecreases ',
                                '(Erdos132.Coverage.ProjectionReducedFinish.retainedOrDecreases ')
            step = f': Step ({root} : Id)'
            if text.count(step) != 1:
                raise ValueError('the generated declaration has an unexpected goal: ' + name)
            text = text.replace(step, f': Step {rank} ({root} : Id)')
        target = output / (weighted_names(name) + '.lean')
        if target == original:
            raise ValueError('a generated weighted module would overwrite its source: ' + name)
        target.write_text(weighted_names(text))
        original.unlink()
    weighted_order = output / f'RankedR{root}.order'
    weighted_order.write_text('\n'.join([rank_module, *map(weighted_names, originals)]) + '\n')
    old_order.unlink()
