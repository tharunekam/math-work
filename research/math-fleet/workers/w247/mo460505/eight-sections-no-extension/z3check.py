import ctypes
import ctypes.util
import json
import sys

with open(sys.argv[1]) as stream:
    domains = json.load(stream)
with open(sys.argv[2]) as stream:
    clauses = json.load(stream)

z3 = ctypes.CDLL(ctypes.util.find_library('z3'))
ptr = ctypes.c_void_p
z3.Z3_mk_config.restype = ptr
z3.Z3_mk_context.argtypes = [ptr]
z3.Z3_mk_context.restype = ptr
z3.Z3_eval_smtlib2_string.argtypes = [ptr, ctypes.c_char_p]
z3.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
context = z3.Z3_mk_context(z3.Z3_mk_config())

def evaluate(source):
    return z3.Z3_eval_smtlib2_string(context, source.encode()).decode().strip()

assertions = []
for j, options in enumerate(domains):
    names = [f'm{j}_{i}' for i in range(len(options))]
    assertions.extend(f'(declare-const {name} Bool)' for name in names)
    assertions.append('(assert (or ' + ' '.join(names) + '))')
    assertions.append('(assert ((_ at-most 1) ' + ' '.join(names) + '))')
    for row in sorted({value for option in options for value in option}):
        support = [name for name, option in zip(names, options) if row in option]
        assertions.append(f'(define-fun l{j}_{row} () Bool (or ' + ' '.join(support) + '))')
for clause in clauses:
    names = [f'l{j}_{row}' for j, row in clause]
    assertions.append('(assert (not (and ' + ' '.join(names) + ')))')
assert evaluate('\n'.join(assertions)) == ''
verdict = evaluate('(check-sat)')
print(verdict)
assert verdict == 'unsat'
