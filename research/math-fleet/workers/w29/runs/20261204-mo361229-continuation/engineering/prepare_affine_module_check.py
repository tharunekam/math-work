"""Assemble a research-only, three-module Lean kernel check of the affine point estimate."""
from pathlib import Path
import json
import hashlib

RUN = Path(__file__).resolve().parents[1]
WORKER = RUN.parents[1]
LANE = WORKER / 'verification-generic-line-counting'
NAMES = ['W29MonicCount', 'W29Bertini', 'W29AffineChart']


def section_without(source, first, after):
    left, at, right = source.partition(first)
    if not at:
        raise ValueError('Missing start marker ' + first)
    _, at, tail = right.partition(after)
    if not at:
        raise ValueError('Missing end marker ' + after)
    return left + at + tail


def module(header, body):
    # All modules explicitly import their kernel-compiled predecessor. Module
    # 1 is a single-source accepted packet with the canonical statement import.
    return header + '\n' + '\n'.join(
        line for line in body.splitlines() if not line.startswith(('import ', '#print axioms'))
    ) + '\n'


def main():
    target = 'import OMAStatements.S_mo_361229'
    monic = (WORKER / 'verification-hypersurface-relative-threshold/probe.lean').read_text()
    geom = (WORKER / 'verification-primitive-generic-plane/probe.lean').read_text()
    # The parameter specialization and line coordinates already come from module 1.
    start = geom.index('section PortModule14')
    stop = geom.index('end PortModule14', start) + len('end PortModule14')
    geom = geom[:start] + geom[stop:]
    geom = section_without(geom, '/-- The literal polynomial substitution defined by scaled affine lines.',
                           '/-- The equality of the two fields')
    chart = (WORKER / 'verification-primitive-open-chart/probe.lean').read_text()
    # Module 2 already establishes integral primitive element existence and the
    # hypersurface presentation. Keep the extra common-open constructions.
    chart = section_without(chart, 'section PortModule12', 'end PortModule12').replace('end PortModule12', '', 1)
    chart = section_without(chart, 'theorem exists_primitive_hypersurface_model',
                            'theorem exists_hypersurface_localization_embedding')
    chart = section_without(chart, 'theorem exists_nonempty_algHom_of_hypersurface_model',
                            'theorem exists_common_principal_open_of_hypersurface_model')
    # Use the current scoped affine transfer fragment, including the explicit
    # domain instance for the literal quotient. Leave its unconditional theorem
    # to the final file, where the hypersurface estimate is also in scope.
    chart = chart[:chart.index('/-- Transfer a point-count estimate for a specific primitive model')]
    affine = (RUN / 'lean/AffineGeometricPointThreshold.lean').read_text()
    affine_prefix, marker, affine_end = affine.partition('/-- Uniform relative point counts')
    if not marker:
        raise ValueError('Missing affine point-count endpoint')
    chart += affine_prefix[affine_prefix.index('/-- Transfer a point-count estimate'):] + '\nend ProfiniteDomain.PointBounds\n'
    primitive = (RUN / 'lean/PrimitiveBertiniIncidence.lean').read_text()
    # Namespace and scoped notation are reopened for the three closed endpoints.
    primitive = primitive[primitive.index('/-- Apply the large-field estimate'):]
    main_source = (target + '\nimport W29AffineChart\nnamespace ProfiniteDomain.PointBounds\n'
                   'open Polynomial ProfiniteDomain.GenericLine\nuniverse u\nnoncomputable section\n' +
                   primitive + '\nnamespace ProfiniteDomain.PointBounds\nopen Polynomial\n'
                   'open scoped nonZeroDivisors\n' + marker + affine_end)
    roots = ['exists_monic_quotient_point_threshold_of_primitive_model',
             'exists_primitive_model_with_point_threshold', 'exists_affine_point_threshold_of_transcendental']
    roots = ['ProfiniteDomain.PointBounds.' + r for r in roots]
    main_source += ''.join('\n#print axioms ' + r + '\n' for r in roots)
    modules = [module(target, monic), module('import W29MonicCount', geom),
               module('import W29Bertini', chart)]
    manifest = {}
    for name, text in zip(NAMES, modules, strict=True):
        data = text.encode()
        if len(data) > 524288:
            raise ValueError('Oversized research module ' + name)
        filename = name + '.lean'
        (LANE / filename).write_bytes(data)
        manifest[filename] = hashlib.sha256(data).hexdigest()
    (LANE / 'probe.lean').write_text(main_source)
    q = json.loads((LANE / 'probe_request.json').read_text())
    q.update(research_modules=manifest,
             source_sha256=hashlib.sha256(main_source.encode()).hexdigest(),
             purpose='Verify the unconditional positive-dimensional affine point-count estimate, '
                     'including its genuine monic, Bertini, and common-open dependencies.',
             requested_helper_axiom_reports=roots, timeout_seconds=1800)
    (LANE / 'probe_request.json').write_text(json.dumps(q, indent=2) + '\n')
    print(q['source_sha256'], manifest)


if __name__ == '__main__':
    main()
