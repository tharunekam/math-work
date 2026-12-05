/**
 * Replace each array entry by the sum of entries that differ from its
 * coordinate in every dimension. The one-axis transforms commute.
 */
function complementTransform(values, dimensions) {
    let stride = 1;
    for (let axis = dimensions.length - 1; axis >= 0; axis--) {
        const width = dimensions[axis];
        const blockWidth = stride * width;
        for (let start = 0; start < values.length; start += blockWidth) {
            for (let offset = 0; offset < stride; offset++) {
                let sum = 0;
                for (let k = 0; k < width; k++) sum += values[start + offset + k * stride];
                for (let k = 0; k < width; k++) {
                    const i = start + offset + k * stride;
                    values[i] = sum - values[i];
                }
            }
        }
        stride = blockWidth;
    }
}

function cellIndex(row, columns) {
    let index = 0;
    for (const column of columns) index = index * column.width + column.L[row];
    return index;
}

function certifiedCapacity(matrix, weights, maximumGroupSize = 12000) {
    const sorted = Array.from(weights).sort((a,b) => a-b);
    const total = sorted.reduce((sum,value) => sum + value, 0);
    if (!Number.isSafeInteger(total)) throw Error("unsafe integer total");
    const firstWildcard = Math.max(0, sorted.length - matrix.w);
    let capacity = sorted.slice(firstWildcard).reduce((sum,value) => sum + value, 0);

    for (let j = 0; j < matrix.C.length;) {
        const group = [matrix.C[j++]];
        let cells = group[0].width;
        while (group.length < 3 && j < matrix.C.length
               && cells * matrix.C[j].width <= maximumGroupSize) {
            const next = matrix.C[j++];
            group.push(next);
            cells *= next.width;
        }
        const missed = new Float64Array(cells);
        for (let i = 0; i < weights.length; i++) missed[cellIndex(i, group)] += weights[i];
        complementTransform(missed, group.map(column => column.width));
        let leastMissed = total;
        for (const value of missed) leastMissed = Math.min(leastMissed, value);
        capacity += total - leastMissed;
    }
    if (!Number.isSafeInteger(capacity)) throw Error("unsafe integer capacity");
    return {total, capacity};
}

export {certifiedCapacity};
