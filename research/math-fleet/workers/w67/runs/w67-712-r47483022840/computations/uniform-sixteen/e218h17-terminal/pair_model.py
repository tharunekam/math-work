"""Integer count constraints for the four-isolate E218/H17 frontier."""
from math import comb

def build(entry, small):
    profile = {2: small, 3: 5 - 2 * small, 4: 5 + small}
    entry = {**entry, 'attachments': [option for option in entry['attachments']
                                     if profile[len(option['ordinary_link'])]]}
    old = entry['rows']
    degrees = [row.bit_count() for row in old]
    columns = []
    for index, option in enumerate(entry['attachments']):
        for source_degree in range(5):
            columns.append((index, source_degree))
    maxima = [10] * len(columns)
    auxiliaries = []
    for vertex in range(4):
        group = {}
        for value in range(11):
            group[value] = len(maxima)
            maxima.append(1)
        auxiliaries.append(group)
    equations = []
    inequalities = []
    profile = {2: small, 3: 5 - 2 * small, 4: 5 + small}
    def values(function):
        return {column: function(entry['attachments'][index], degree)
                for column, (index, degree) in enumerate(columns)
                if function(entry['attachments'][index], degree)}
    for size in (2, 3, 4):
        equations.append((values(lambda option, degree: int(len(option['ordinary_link']) == size)), profile[size]))
    equations.append((values(lambda option, degree: comb(degree, 2)), 28))
    arc_row = values(lambda option, degree: -degree - option['incoming'].bit_count() - option['outgoing'].bit_count())
    inequalities.append((arc_row, sum(degrees) - 61))
    for vertex in range(4):
        equations.append((values(lambda option, degree: option['degree'][vertex]),
                          22 - 2 * entry['ordinary_degrees'][vertex]))
        equations.append(({column: 1 for column in auxiliaries[vertex].values()}, 1))
        row = values(lambda option, degree: int(option['incoming'] >> vertex & 1))
        row.update({column: -value for value, column in auxiliaries[vertex].items()})
        equations.append((row, 0))
        row = values(lambda option, degree: degree * int(option['outgoing'] >> vertex & 1))
        row.update({column: comb(value, 2) for value, column in auxiliaries[vertex].items()})
        fork_inside = 3 - entry['ordinary_degrees'][vertex]
        target = 32 - fork_inside - (30 - (22 - 2 * entry['ordinary_degrees'][vertex]))
        equations.append((row, target))
    types = entry['attachments']
    type_count = len(types)
    by_type = [{} for _ in types]
    by_row = {}
    for column, (index, degree) in enumerate(columns):
        by_type[index][column] = 1
        by_row[index, degree] = column
    incident = [{} for _ in types]
    mixed = [[{} for _ in range(4)] for _ in types]
    incoming_forks = [{} for _ in types]
    old_outgoing = {(index, degree): {} for index, degree in columns if degree}
    level_pairs = {}
    diagonals = [{} for _ in types]
    def add(row, column, value):
        row[column] = row.get(column, 0) + value
    for left in range(type_count):
        for right in range(left, type_count):
            left_type, right_type = types[left], types[right]
            common = set(map(tuple, left_type['ordinary_link'])) & set(map(tuple, right_type['ordinary_link']))
            choices = [(None, 0)]
            choices.extend((left, degree) for index, degree in columns if index == left and degree)
            if right != left:
                choices.extend((right, degree) for index, degree in columns if index == right and degree)
            for source, degree in choices:
                forbidden = left_type['incoming'] & right_type['incoming']
                if source is not None:
                    forbidden |= types[source]['outgoing']
                ordinary = 15 ^ forbidden
                if any(ordinary >> a & 1 and ordinary >> b & 1 for a, b in common):
                    continue
                column = len(maxima)
                maxima.append(45)
                add(incident[left], column, 1)
                add(incident[right], column, 1)
                if left == right:
                    diagonals[left][column] = 1
                level = tuple(sorted((len(left_type['ordinary_link']), len(right_type['ordinary_link']))))
                level_pairs.setdefault(level, {})[column] = 1
                for vertex in range(4):
                    if ordinary >> vertex & 1:
                        add(mixed[left][vertex], column, 1)
                        add(mixed[right][vertex], column, 1)
                if source is not None:
                    old_outgoing[source, degree][column] = 1
                    destination = right if source == left else left
                    add(incoming_forks[destination], column, degree - 1)
    for (index, degree), row in old_outgoing.items():
        row[by_row[index, degree]] = -degree
        equations.append((row, 0))
    for index, option in enumerate(types):
        row = incident[index]
        row.update({column: -9 for column in by_type[index]})
        equations.append((row, 0))
        for vertex in range(4):
            row = mixed[index][vertex]
            row.update({column: -(7 - option['degree'][vertex]) for column in by_type[index]})
            equations.append((row, 0))
        level = len(option['ordinary_link'])
        lower = incoming_forks[index].copy()
        upper = incoming_forks[index].copy()
        for column, (source, degree) in enumerate(columns):
            if source == index:
                lower[column] = comb(degree, 2) - (11 - level)
                upper[column] = comb(degree, 2) - (13 - level)
        inequalities.append(({column: -value for column, value in lower.items()}, 0))
        inequalities.append((upper, 0))
        row = {column: 2 for column in diagonals[index]}
        row.update({column: -(profile[level] - 1) for column in by_type[index]})
        inequalities.append((row, 0))
    for (left, right), row in level_pairs.items():
        count = profile[left] * profile[right] if left != right else comb(profile[left], 2)
        equations.append((row, count))
    return inequalities + equations + [({column: -value for column, value in row.items()}, -bound)
                                       for row, bound in equations], maxima
