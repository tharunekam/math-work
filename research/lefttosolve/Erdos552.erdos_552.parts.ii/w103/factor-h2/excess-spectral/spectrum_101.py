"""A ternary certificate that recovers the one-step cycle from C_101^22."""
import json

order, radius, modulus = 101, 22, 3
dilates = [pow(modulus, index, order) for index in range((order-1)//2)]
inverses = [pow(a, -1, order) for a in dilates]
def in_dilate(residue, inv):
    z = residue*inv % order
    return int(1 <= z <= radius or order-radius <= z < order)

matrix = [[in_dilate(q, inv) for inv in inverses] + [int(q == 1)]
          for q in range(1, 51)]
for column in range(50):
    pivot = next(i for i in range(column, 50) if matrix[i][column])
    matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
    scale = pow(matrix[column][column], -1, modulus)
    matrix[column] = [scale*x % modulus for x in matrix[column]]
    for i,row in enumerate(matrix):
        if i != column:
            multiple = row[column]
            matrix[i] = [(v-multiple*w) % modulus for v,w in zip(row,matrix[column])]
coefficients = [r[-1] for r in matrix]
for residue in range(order):
    total = sum(c*in_dilate(residue, inv) for c,inv in zip(coefficients, inverses))
    assert total % modulus == int(residue in (1,order-1))
if __name__ == '__main__':
    print(json.dumps(dict(order=order,radius=radius,modulus=modulus,
                          rank=50,coefficients=coefficients,inverses=inverses)))
