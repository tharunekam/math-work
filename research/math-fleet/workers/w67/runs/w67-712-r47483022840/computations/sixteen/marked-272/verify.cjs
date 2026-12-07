'use strict';
const fs = require('node:fs');
const zlib = require('node:zlib');
const assert = require('node:assert/strict');
const crypto = require('node:crypto');

function pop(u) {
  u -= (u >>> 1) & 0x55555555;
  u = (u & 0x33333333) + ((u >>> 2) & 0x33333333);
  return (((u + (u >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function read(path) {
  let input = fs.readFileSync(path);
  if (input[0] === 31 && input[1] === 139) input = zlib.gunzipSync(input);
  return input;
}

function parse(word, n) {
  const links = new Uint16Array(n*n), degrees = new Uint8Array(n);
  let edges = 0, pos = 0;
  for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) for (let k=j+1;k<n;k++) {
    const bit = word[pos++];
    if (bit === '0') continue;
    assert.equal(bit,'1'); edges++;
    for (const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]]) {
      links[a*n+b] |= 1<<c; links[b*n+a] |= 1<<c; degrees[a]++;
    }
  }
  assert.equal(pos,word.length);
  return {links,degrees,edges};
}

function packing(links, n, outside, destinations, wanted) {
  const edges = [], used = new Uint16Array(n);
  for(let i=0;i<n;i++) if(outside>>i&1) {
    for(let j=i+1;j<n;j++) if(outside>>j&1) {
      const colors = destinations & links[n*i+j];
      if(colors) edges.push([i,j,colors]);
    }
  }
  function visit(index, left) {
    if(left === 0) return true;
    if(edges.length-index < left) return false;
    let best=index, width=9;
    for(let k=index;k<edges.length;k++) {
      const [a,b,colors] = edges[k];
      const size = pop(colors & ~(used[a]|used[b]));
      if(size < width) { best=k; width=size; if(!size) break; }
    }
    [edges[best],edges[index]] = [edges[index],edges[best]];
    const [a,b,colors] = edges[index];
    for(let mask=colors & ~(used[a]|used[b]);mask;mask &= mask-1) {
      const color=mask & -mask; used[a]|=color; used[b]|=color;
      if(visit(index+1,left-1)) return true;
      used[a]^=color; used[b]^=color;
    }
    if(visit(index+1,left)) return true;
    [edges[best],edges[index]] = [edges[index],edges[best]];
    return false;
  }
  return visit(0,wanted);
}

function verify(path,n) {
  const input=read(path), words=input.toString().trimEnd().split(/\r?\n/);
  const subsets=[];
  for(let m=0;m<1<<n;m++) if(pop(m)===8) subsets.push(m);
  const output={ordinary:words.length,sha256:crypto.createHash('sha256').update(input).digest('hex'),byEdges:{}};
  for(const word of words) {
    const {links,degrees,edges}=parse(word,n);
    const stats=output.byEdges[edges] ??= {families:0,flags:0,failures:0};
    stats.families++;
    let high=0;
    for(let i=0;i<n;i++) if(degrees[i]>=48) high|=1<<i;
    for(const O of subsets) {
      if(n===14 && (O & ~high)) continue;
      stats.flags++;
      const R=((1<<n)-1)^O;
      const bound=n===13?edges-166:edges-208;
      if(!packing(links,n,R,O,bound)) stats.failures++;
    }
  }
  return output;
}

const result=[verify(process.argv[2],13)];
if(process.argv.length===5) result.push(verify(process.argv[3],14),verify(process.argv[4],14));
console.log(JSON.stringify(result,null,2));
assert.equal(result[0].ordinary,13715);
assert.equal(result[0].byEdges[173].flags,13577*1287);
assert.equal(result[0].byEdges[174].flags,138*1287);
for(const row of result) for(const data of Object.values(row.byEdges)) assert.equal(data.failures,0);
