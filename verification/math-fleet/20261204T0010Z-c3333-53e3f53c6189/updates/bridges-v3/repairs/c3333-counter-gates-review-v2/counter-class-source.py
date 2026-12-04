class CounterCNF:
    """Full-adder counter: a propositional definition of an integer sum."""
    def __init__(self, next_id, clauses):
        self.n = next_id
        self.clauses = clauses
        self.gates = []

    def new(self):
        self.n += 1
        return self.n

    def full_adder(self, a, b, c):
        s, carry = self.new(), self.new()
        for bits in product((False, True), repeat=3):
            parity = sum(bits) % 2
            self.clauses.append([(-v if z else v) for v, z in zip((a, b, c), bits)]
                                + ([s] if parity else [-s]))
        self.clauses.extend([[-a, -b, carry], [-a, -c, carry], [-b, -c, carry],
                             [a, b, -carry], [a, c, -carry], [b, c, -carry]])
        self.gates.append(("full", (a, b, c), (s, carry)))
        return s, carry

    def half_adder(self, a, b):
        s, carry = self.new(), self.new()
        self.clauses.extend([[a, b, -s], [-a, -b, -s], [a, -b, s], [-a, b, s],
                             [-a, -b, carry], [a, -carry], [b, -carry]])
        self.gates.append(("half", (a, b), (s, carry)))
        return s, carry

    def sum_bits(self, literals):
        pending = defaultdict(list)
        pending[0].extend(literals)
        out = []
        level = 0
        while pending:
            row = pending.pop(level, [])
            while len(row) >= 3:
                a, b, c = row.pop(), row.pop(), row.pop()
                s, carry = self.full_adder(a, b, c)
                row.append(s)
                pending[level+1].append(carry)
            if len(row) == 2:
                s, carry = self.half_adder(*row)
                row = [s]
                pending[level+1].append(carry)
            out.append(row[0] if row else None)
            level += 1
        return out

    def exact_sum(self, literals, total):
        bits = self.sum_bits(literals)
        if total < 0 or total >= 2 ** len(bits):
            self.clauses.append([])
            return
        for i, lit in enumerate(bits):
            wanted = bool((total >> i) & 1)
            if lit is None:
                if wanted:
                    self.clauses.append([])
            else:
                self.clauses.append([lit if wanted else -lit])
