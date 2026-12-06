function audit() {
  const observations = { initial_rows: 0, edge_values: 0, exterior_values: 0,
    site_window_pairs: 0, center_defects: 0, masked_east_defects: 0,
    largest_observed_first_witness: 0, sharp_radius_witnesses: 0 };
  const min = -128, max = 144, stop = 45;
  for (const edge of [-4, 0, 3]) {
    for (let word = 1; word < 64; word += 2) {
      for (const tail of [0, 5, 11, 15]) {
        observations.initial_rows++;
        const grid = [Array.from({length: max-min+1}, (_, i) => {
          const j = min+i-edge;
          if (j < 0) return 0;
          if (j < 6) return (word >>> j) & 1;
          return (tail >>> ((j-6) % 4)) & 1;
        })];
        for (let t = 0; t < stop; t++) {
          const row = grid[t];
          grid.push(row.map((_, i) => (row[i-1] || 0) ^ (row[i] | (row[i+1] || 0))));
        }
        const at = (t, x) => {
          if (x-t < min || x+t > max || t > stop) throw Error("outside exact light cone");
          return grid[t][x-min];
        };
        for (let t = 0; t <= stop; t++) {
          if (at(t,edge-t) !== 1) throw Error("moving edge");
          observations.edge_values++;
          for (let x=edge-t-5; x<edge-t; x++) {
            if (at(t,x) !== 0) throw Error("moving exterior");
            observations.exterior_values++;
          }
        }
        for (let c=-9; c<=9; c++) for (let T=0; T<11; T++) for (let U=T+1; U<=14; U++) {
          const D=Math.abs(c-edge+U);
          let seen=false;
          for (let i=0;i<=D;i++) {
            if (at(T+i,c)!==at(U+i,c)) {
              observations.center_defects++;
            } else if (i<D && !at(T+i,c) && at(T+i,c+1)!==at(U+i,c+1)) {
              observations.masked_east_defects++;
            } else continue;
            observations.largest_observed_first_witness=Math.max(observations.largest_observed_first_witness,i);
            if (i===D) observations.sharp_radius_witnesses++;
            seen=true;
            break;
          }
          if (!seen) throw Error("missing local witness");
          observations.site_window_pairs++;
        }
      }
    }
  }
  return observations;
}

console.log(JSON.stringify(audit(),null,2));
