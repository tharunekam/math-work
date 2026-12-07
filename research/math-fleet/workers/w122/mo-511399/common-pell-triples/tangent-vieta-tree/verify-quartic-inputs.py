"""Exact parity-pattern elimination for the degree-four arithmetic-input case."""
from itertools import product
import sympy as sp

u, r, h, z = sp.symbols("u r h z")


def eliminate_constant_linear(equations, variables):
    """Only substitutions with a nonzero rational coefficient are used."""
    while True:
        replacement = None
        for equation in equations:
            for variable in variables:
                polynomial = sp.Poly(equation, variable)
                if polynomial.degree() != 1:
                    continue
                coefficient = polynomial.coeff_monomial(variable)
                if coefficient.is_number and coefficient != 0:
                    replacement = (variable, -equation.subs(variable, 0) / coefficient)
                    break
            if replacement is not None:
                break
        if replacement is None:
            return equations, variables
        variable, value = replacement
        variables.remove(variable)
        equations = [sp.expand(equation.subs(variable, value)) for equation in equations]
        equations = [equation for equation in equations if equation != 0]
        if any(equation.is_number for equation in equations):
            return equations, variables


def check_case(mark, alpha, beta, gamma):
    epsilon = 0 if mark == 1 else 1
    phi = u*u - u - 1
    factors = [
        u**epsilon * (u-1)**alpha * (u+1)**beta,
        u**epsilon * phi**gamma,
        (u-1)**alpha * (u+1)**beta * phi**gamma,
    ]
    factors[mark] *= u-r
    degrees = [
        (degree - sp.degree(factor, u)) // 2
        for degree, factor in zip((4, 5, 6), factors)
    ]
    variables = []
    monic_squares = []
    for index, degree in enumerate(degrees):
        coefficients = sp.symbols(f"v{index}_0:{degree}")
        variables.extend(coefficients)
        monic_squares.append(u**degree + sum(
            coefficients[j] * u**j for j in range(degree)
        ))
    normalized = [
        sp.expand(factor * root**2)
        for factor, root in zip(factors, monic_squares)
    ]
    first = normalized[1] - (u+1)*normalized[0] + h*u
    second = normalized[2] - u*u*normalized[0] + h*(u*u-1)
    equations = (
        sp.Poly(first, u).all_coeffs()
        + sp.Poly(second, u).all_coeffs()
        + [h*z - 1]
    )
    variables.extend((r, h, z))
    equations, variables = eliminate_constant_linear(equations, variables)
    basis = sp.groebner(equations, *variables, order="grevlex", domain=sp.QQ)
    assert list(basis) == [1], (mark, alpha, beta, gamma, basis)
    return [mark, alpha, beta, gamma]


def main():
    passed = []
    for mark in range(3):
        parity = 1 if mark == 2 else 0
        for alpha, beta, gamma in product(range(2), repeat=3):
            if (alpha + beta) % 2 == parity:
                passed.append(check_case(mark, alpha, beta, gamma))
    assert len(passed) == 12
    print("All 12 degree-four parity patterns give the unit ideal over QQ.")


if __name__ == "__main__":
    main()
