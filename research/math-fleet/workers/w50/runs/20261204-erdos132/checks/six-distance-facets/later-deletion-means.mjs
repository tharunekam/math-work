// Check the deletion mean obstruction for all (rare size, largest size)
// pairs in the 15- and 16-site cases with at most seven realized distances.
// Run: node later-deletion-means.mjs path/to/seven-distances
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {join} from "node:path";

const root = process.argv[2];
const sources = {"fourteen":"65aac456b0a7f6bbbf5215cdbab2ad6089376c39","fifteen":"93dc0f859fcef39af2b74940cb505f4f0b5ce8dc"};
function spectra(folder, n) {
  const bytes = readFileSync(join(root,folder,"result.json"));
  const hash = createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  assert.equal(hash,sources[folder]);
  const data = JSON.parse(bytes);
  const lists = new Map();
  function add(counts) {
    assert.equal(counts.reduce((a,b)=>a+b,0),n*(n-1)/2);
    assert.equal(counts.length,7);
    counts.sort((a,b)=>a-b);
    lists.set(counts.join(","),counts);
  }
  for(const model of data.sets) {
    assert.equal(model.points.length,n);
    assert.deepEqual([model.A,model.B,model.C],["1","1","1/2"]);
    const counts = {};
    for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
      const x=Number(model.points[i][0])-Number(model.points[j][0]);
      const y=Number(model.points[i][1])-Number(model.points[j][1]);
      assert.ok(Number.isSafeInteger(x) && Number.isSafeInteger(y));
      const d=x*x+x*y+y*y;
      assert.ok(Number.isSafeInteger(d) && d>0);
      counts[d]=(counts[d]??0)+1;
    }
    assert.deepEqual(counts,model.census);
    add(Object.values(counts));
  }
  if(n===14){
    assert.deepEqual(data.plus,["the regular 13-gon with its centre","the regular 14-gon",
      "the regular 15-gon minus a vertex"]);
    add([13,13,13,13,13,13,13]);
    add([7,14,14,14,14,14,14]);
  } else {
    assert.equal(data.plus,"the regular 15-gon");
    add([15,15,15,15,15,15,15]);
  }
  return [...lists.values()];
}

function excludes(n, table) {
  const total=n*(n-1)/2;
  let parameterPairs=0,compatibleParents=0;
  for(let rare=1;rare<=n;rare++) {
    for(let high=n+1;rare+high+5*(n+1)<=total;high++) {
      parameterPairs++;
      const edges=[];
      for(const row of table) for(let i=0;i<7;i++) for(let j=0;j<7;j++) {
        if(i===j || row[i]>rare || row[j]>high) continue;
        const other=row.filter((_,k)=>k!==i && k!==j);
        if(other.every(d=>d<=high) &&
           rare+high+other.reduce((s,d)=>s+Math.max(n+1,d),0)<=total)
          edges.push([row[i],row[j]]);
      }
      if(!edges.length) continue;
      compatibleParents++;
      function brackets(column,value) {
        const target=(n-2)*value;
        return edges.some(row=>n*row[column]<=target) && edges.some(row=>target<=n*row[column]);
      }
      assert.ok(!(brackets(0,rare) && brackets(1,high)), JSON.stringify([n,rare,high]));
    }
  }
  return {n,inputSpectra:table.length,parameterPairs,compatibleParents,feasibleOneRarePairs:0};
}
console.log(JSON.stringify([excludes(15,spectra("fourteen",14)),
  excludes(16,spectra("fifteen",15))],null,2));
