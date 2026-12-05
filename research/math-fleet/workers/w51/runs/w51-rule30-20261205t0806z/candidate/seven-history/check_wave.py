"""Verify black-run synchronization on finite strips with adversarial far inputs."""
import json

def advance(word, width, driver, outer):
    mask = (1 << width) - 1
    return (((word << 1) | driver) ^ (word | (word >> 1) | (outer << (width-1)))) & mask

def images(width, depth):
    state = set(range(1 << width))
    result = [state]
    for _ in range(depth):
        state = {advance(x,width,1,b) for x in state for b in (0,1)}
        result.append(state)
    return result

def row_signatures(width, maximum=60):
    size = 1 << width
    black_images = images(width, maximum)
    transitions = [[advance(x,width,a,b) for a in (0,1) for b in (0,1)] for x in range(size)]
    old = [1]*size
    horizons = [0]*(maximum+1)
    for depth in range(1, 3*width+1):
        ids = {}
        new = [0]*size
        first_white = [None]*size
        for x, (u,v,w,z) in enumerate(transitions):
            if old[u] and old[u] == old[v]:
                first_white[x] = (x&1, old[u])
                if old[w] and old[w] == old[z]:
                    key = (x&1, old[u], old[w])
                    new[x] = ids.setdefault(key,len(ids)+1)
        for r, reachable in enumerate(black_images):
            if horizons[r] != depth-1:
                continue
            values = {first_white[x] for x in reachable}
            if len(values) == 1 and None not in values:
                horizons[r] = depth
        old = new
        if depth not in horizons:
            break
    return horizons

def explicit_products(width, maximum=28):
    # Distinct state pairs have the same left driver and independent right inputs.
    answer = []
    for states in images(width, maximum):
        pairs = {(x,y) for x in states for y in states if x<=y}
        age = 0
        while all((x&1)==(y&1) for x,y in pairs):
            pairs = {tuple(sorted((advance(x,width,d,a),advance(y,width,d,b))))
                     for x,y in pairs for d in ((0,) if age==0 else (0,1)) for a in (0,1) for b in (0,1)}
            age += 1
        answer.append(age)
    return answer

if __name__ == '__main__':
    result = {}
    for width in (6,8,10,12,14,16):
        measured = row_signatures(width)
        if width <= 8:
            controls = explicit_products(width)
            assert measured[:len(controls)] == controls
        breaks = [[i,v] for i,v in enumerate(measured) if i and v!=measured[i-1]]
        expected = [[7*j+2,4*j] for j in range(1,(width-4)//2+1)]
        assert breaks == expected, (width,breaks,expected)
        result[str(width)] = breaks
    medium = row_signatures(18, 53)
    thresholds = [[i,v] for i,v in enumerate(medium) if i and v!=medium[i-1]]
    assert thresholds == [[9,4],[16,8],[23,12],[30,16],[36,20],[43,24],[50,28]]
    result['18'] = thresholds
    print(json.dumps({'uniform_horizons':result,'independent_product_widths':[6,8],
                      'far_inputs':'arbitrary on every tick','first_driver_after_run':'white'},sort_keys=True))
