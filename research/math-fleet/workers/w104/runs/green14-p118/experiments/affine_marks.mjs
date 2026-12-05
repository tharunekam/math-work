export const boardSize = 218;
const board = (1n << 218n) - 1n;
const bit = p => 1n << BigInt(p);

export function blank() {
  return {mirror: 0n, twice: 0n, evens: 0n, odds: 0n, blue: 0n};
}

export function additions(state, pivot) {
  const p = BigInt(pivot);
  const endpoints = ((state.mirror << (2n*p)) >> 218n) | (state.twice >> p);
  const halves = pivot % 2 ? state.odds : state.evens;
  const midpoints = halves << BigInt(Math.floor(pivot/2) + pivot%2);
  return (endpoints | midpoints) & (board ^ bit(pivot));
}

export function mark(state, p, red) {
  if (!Number.isInteger(p) || p<0 || p>=boardSize) throw Error("point out of range");
  if (!red) return {...state, blue: state.blue | bit(p)};
  const both = additions(state, p);
  const h = bit(Math.floor(p/2));
  return {mirror: state.mirror | bit(boardSize - p), twice: state.twice | bit(2*p),
          evens: state.evens | (p%2 ? 0n : h), odds: state.odds | (p%2 ? h : 0n),
          blue: state.blue | both};
}

function originalCompletions(a,p) {
  if (a===p) return 0n;
  const qs = [2*a-p,2*p-a];
  if ((a+p)%2===0) qs.push((a+p)/2);
  let result=0n;
  for (const q of qs) if (q>=0 && q<boardSize) result |= bit(q);
  return result;
}

export function verifyPairs() {
  let checked=0;
  let nonempty=0;
  for(let a=0;a<boardSize;++a) {
    const state=mark(blank(),a,true);
    for(let p=0;p<boardSize;++p) {
      const expected=originalCompletions(a,p);
      if(additions(state,p)!==expected) throw Error("invalid pair "+a+","+p);
      ++checked;
      if(expected) ++nonempty;
    }
  }
  return {checked,nonempty};
}

export function verifyTrace(trace) {
  let start=blank();
  for(const [p,v] of [...trace.pins].reverse()) start=mark(start,p,v);
  const visited=new Set();
  function test(i,s) {
    if(visited.has(i)) throw Error("recurring node");
    visited.add(i);
    const [kind,...v]=trace.nodes[i];
    if(kind==="branch") {
      test(v[1],mark(s,v[0],true));
      test(v[2],mark(s,v[0],false));
      return;
    }
    const [a,d]=v;
    if(!(d>0 && a>=0 && a+14*d<boardSize)) throw Error("invalid row");
    let row=0n;
    for(let j=0;j<15;++j) row|=bit(a+j*d);
    if(kind==="conflict") {
      if((s.blue&row)!==row) throw Error("unclosed row");
      return;
    }
    if(kind!=="singleton" || ((s.blue|bit(v[2]))&row)!==row) throw Error("unverified singleton");
    test(v[3],mark(s,v[2],true));
  }
  test(trace.root,start);
  if(visited.size!==trace.nodes.length) throw Error("unvisited nodes");
  return visited.size;
}
