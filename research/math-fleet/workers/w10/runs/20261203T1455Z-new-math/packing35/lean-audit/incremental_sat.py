"""Small projection helpers for PySAT; no solver calls occur on import.

Use a dedicated Solver instance for an enumeration. Blocks are permanent
clauses. Pass the active case assumptions to restrict a block to that case.
These helpers do not produce or verify a mathematical UNSAT certificate.
"""


def normalize_literals(literals):
    """Preserve order, reject zero/non-integer literals, remove duplicates."""
    result = []
    seen = set()
    for literal in literals:
        if type(literal) is not int or literal == 0:
            raise ValueError("SAT literals must be nonzero integers")
        if literal not in seen:
            seen.add(literal)
            result.append(literal)
    return result


def model_assignment(model):
    """Return explicit variable values; never fill missing model variables."""
    if model is None:
        raise ValueError("A SAT model is required")
    result = {}
    for literal in normalize_literals(model):
        variable = abs(literal)
        value = literal > 0
        if variable in result and result[variable] != value:
            raise ValueError("Model contains contradictory literals")
        result[variable] = value
    return result


def project_model(model, variables):
    """Return signed model literals in the specified projection order."""
    variables = tuple(variables)
    if any(type(v) is not int or v <= 0 for v in variables):
        raise ValueError("Projection variable IDs must be positive integers")
    if len(set(variables)) != len(variables):
        raise ValueError("Projection variable IDs must be distinct")
    assignment = model_assignment(model)
    if any(v not in assignment for v in variables):
        raise ValueError("Model omits a requested projection variable")
    return tuple(v if assignment[v] else -v for v in variables)


def blocking_clause(model, variables, assumptions=()):
    """Exclude exactly this projected assignment when all assumptions hold.

    The result is (not A_1 or ... or not A_k or not p_1 or ... or not p_m).
    Omitting assumptions makes the projected block global. An empty projection
    excludes the whole assumption context; without assumptions it is empty.
    """
    assignment = model_assignment(model)
    assumptions = normalize_literals(assumptions)
    if any(assignment.get(abs(lit)) != (lit > 0) for lit in assumptions):
        raise ValueError("Model does not satisfy every supplied assumption")
    profile = project_model(model, variables)
    return normalize_literals([-lit for lit in assumptions] + [-lit for lit in profile])


def block_projection(solver, model, variables, assumptions=()):
    """Add a projection block and return the exact newly added clause."""
    clause = blocking_clause(model, variables, assumptions)
    solver.add_clause(clause)
    return clause


def model_satisfies(model, clauses, assumptions=()):
    """Check a complete witness against the supplied CNF and assumptions."""
    assignment = model_assignment(model)
    for clause in clauses:
        literals = normalize_literals(clause)
        if any(abs(literal) not in assignment for literal in literals):
            raise ValueError("Model omits a variable present in the CNF")
        if not any(assignment[abs(literal)] == (literal > 0) for literal in literals):
            return False
    for literal in normalize_literals(assumptions):
        if abs(literal) not in assignment:
            raise ValueError("Model omits an assumption variable")
        if assignment[abs(literal)] != (literal > 0):
            return False
    return True
