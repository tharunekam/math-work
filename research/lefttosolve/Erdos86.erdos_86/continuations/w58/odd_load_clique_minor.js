"use strict";

function parity(mask) {
  let result = 0;
  while (mask) {
    mask &= mask - 1;
    result ^= 1;
  }
  return result;
}

function check(ok) {
  if (!ok) throw new Error("hypercube minor certificate failed");
}

function inspect(m) {
  const labels = 2 ** m;
  const mask = labels - 1;
  const horizontal = 2 * m;
  const n = horizontal + 1;
  const vertices = 2 ** n;
  const neighbors = new Uint32Array(n);
  // Orient a Hamilton cycle, then orient unspecified pairs by index.
  for (let i = 0; i < horizontal; i++) {
    for (let j = i + 1; j < horizontal; j++) {
      if (i === 0 && j === horizontal - 1) neighbors[j] |= 1 << i;
      else neighbors[i] |= 1 << j;
    }
    if (i > 0) neighbors[i] |= 1 << horizontal;
  }
  neighbors[horizontal] = 1;
  const label = new Uint16Array(vertices);
  for (let x = 0; x < vertices; x++) {
    label[x] = (x >> horizontal) ? ((x >> m) & mask) : x & mask;
  }
  const position = (x, i) => x * n + i;
  const target = new Int8Array(vertices * n);
  const totals = new Int32Array(n);
  const times = new Uint16Array(vertices * n);
  const adj = Array.from({length: labels}, () => new Uint8Array(labels));
  let edges = 0;
  let squares = 0;
  for (let x = 0; x < vertices; x++) {
    for (let i = 0; i < n; i++) {
      if ((x >> i) & 1) continue;
      const y = x ^ (1 << i);
      const sign = 1 - 2 * parity(x & neighbors[i]);
      const same = label[x] === label[y];
      const value = same ? sign : 0;
      target[position(x,i)] = target[position(y,i)] = value;
      totals[i] += value;
      adj[label[x]][label[y]] = adj[label[y]][label[x]] = 1;
      edges++;
    }
  }
  for (const v of totals) check(v === 0);
  let reached = 0;
  for (let a = 0; a < labels; a++) {
    const start = a + (a << m);
    const seen = new Set([start]);
    const queue = [start];
    for (let j = 0; j < queue.length; j++) {
      for (let i = 0; i < n; i++) {
        const y = queue[j] ^ (1 << i);
        if (label[y] === a && !seen.has(y)) {
          queue.push(y);
          seen.add(y);
        }
      }
    }
    check(seen.size === 2 * labels);
    reached += seen.size;
    for (let b = 0; b < labels; b++) check(adj[a][b]);
  }
  check(reached === vertices);
  let innerProducts = 0;
  for (let a = 0; a < labels; a++) for (let b = a; b < labels; b++) {
    let inner = 0;
    for (let t = 0; t < labels; t++) inner += 1 - 2 * parity(t & (a ^ b));
    check(inner === (a === b ? labels : 0));
    innerProducts++;
  }
  const present = new Uint8Array(vertices*n);
  for (let t = 0; t < labels; t++) {
    for (let x = 0; x < vertices; x++) for (let i = 0; i < n; i++) {
      const y = x ^ (1 << i);
      const exponent = parity(x & neighbors[i]) ^ parity(t & label[x]) ^ parity(t & label[y]);
      present[position(x,i)] = 1-exponent;
      times[position(x,i)] += 1-exponent;
    }
    for (let x = 0; x < vertices; x++) {
      for (let i = 0; i < n; i++) if (!(x & (1 << i))) {
        for (let j = i+1; j < n; j++) if (!(x & (1 << j))) {
          const side = [position(x,i), position(x,j), position(x^(1<<i),j), position(x^(1<<j),i)];
          let total = 0, fourSlots = 0;
          for (const e of side) {
            total += present[e];
            fourSlots += 2*(1+target[e]);
          }
          check(total === 1 || total === 3);
          check((fourSlots & 1) === 0);
          squares++;
        }
      }
    }
  }
  for (let e = 0; e < times.length; e++) check(2*times[e] === labels*(1+target[e]));
  return {m, dimension:n, labels, edges, checkedSignedSquares:squares,
    physicalFourSlotCongruences:squares/labels, directionalZeroSums:n, classPairs:innerProducts,
    certifiedMinimumOddCopies:labels};
}

function twoTranslate(m) {
  const N=2**m, mask=N-1, w=2*m, s=w+1, z=s+1, n=z+1, vertices=2**n;
  const axis=new Uint32Array(n);
  for(let i=0;i<s;i++)for(let j=i+1;j<s;j++) {
    if(i===0 && j===s-1)axis[j]|=1<<i;
    else axis[i]|=1<<j;
  }
  axis[s]=(1<<s)-1;
  axis[z]=(1<<z)-1;
  const label=x=>x&(1<<s)?(x>>m)&mask:x&mask;
  const loc=(x,i)=>x*n+i;
  const h=new Uint8Array(vertices*n), counts=new Uint16Array(vertices*n);
  const srcBalance=new Int32Array(n), hist=[0,0,0,0,0];
  let physical=0, completeSquareChecks=0, fourierTests=0;
  for(let x=0;x<vertices;x++)for(let i=0;i<n;i++) {
    const y=x^(1<<i), crossing=label(x)!==label(y);
    const ref=parity(x&axis[i]);
    h[loc(x,i)]=1-(ref^((i!==z && (x&(1<<z)) && crossing)?1:0));
    if(!(x&(1<<i)))srcBalance[i]+=2*h[loc(x,i)]-1;
  }
  for(const a of srcBalance)check(a===0);
  for(let x=0;x<vertices;x++)for(let i=0;i<n;i++)if(!(x&(1<<i)))
    for(let j=i+1;j<n;j++)if(!(x&(1<<j))) {
      const total=h[loc(x,i)]+h[loc(x,j)]+h[loc(x^(1<<i),j)]+h[loc(x^(1<<j),i)];
      hist[total]++;
    }
  check(hist[0]===0 && hist[4]===0);
  const sample=new Uint8Array(vertices*n);
  for(let t=0;t<N;t++) {
    const balance=new Int32Array(n);
    for(let x=0;x<vertices;x++)for(let i=0;i<n;i++){
      const y=x^(1<<i), ref=parity(x&axis[i]);
      const sign=1-(ref^parity(t&(label(x)^label(y))));
      sample[loc(x,i)]=sign;counts[loc(x,i)]+=sign;
      if(!(x&(1<<i)))balance[i]+=2*sign-1;
    }
    for(const a of balance)check(a===0);
    for(let x=0;x<vertices;x++)for(let i=0;i<n;i++)if(!(x&(1<<i)))
      for(let j=i+1;j<n;j++)if(!(x&(1<<j))) {
        const total=sample[loc(x,i)]+sample[loc(x,j)]+sample[loc(x^(1<<i),j)]+sample[loc(x^(1<<j),i)];
        check(total===1||total===3);completeSquareChecks++;
      }
  }
  for(let x=0;x<vertices;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))) {
    check(2*counts[loc(x,i)]===N*(h[loc(x,i)]+h[loc(x^(1<<z),i)]));physical++;
  }
  for(let u=0;u<N;u++)for(let v=0;v<N;v++) {
    let numerator=0;
    for(let a=0;a<N;a++)for(let b=0;b<N;b++){
      const x=a+(b<<m);
      const target=h[loc(x,s)]+h[loc(x^(1<<z),s)]-1;
      numerator+=target*(1-2*parity((a&u)^(b&v)));
    }
    check(numerator===(u===v?N:0));fourierTests++;
  }
  return {m,n,directionsBalanced:n, sourceFaceHistogram:hist,
    coveredCopies:2, oddCopies:N, exactPrescribedEdges:physical, oddSquareChecks:completeSquareChecks, fourierTests};
}
function tradesThree() {
  const face=[];
  const edge=(x,i)=>1<<(4*i + x%(1<<i) + ((x>>(i+1))<<i));
  for(let x=0;x<8;x++)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(!(x&((1<<i)|(1<<j)))) {
    const a=edge(x,i), b=edge(x,j), c=edge(x^(1<<j),i), d=edge(x^(1<<i),j);
    face.push([a|b|c|d,a|c,b|d]);
  }
  const holes=new Int8Array(4096),odd=[];
  const pop=a=>{let s=0;for(;a;a&=a-1)s++;return s;};
  for(let h=0;h<4096;h++){
    let z=0,full=false,allOdd=true;
    for(const [f]of face){const t=pop(h&f);if(t===0)z++;if(t===4)full=true;if(t%2===0)allOdd=false;}
    holes[h]=full?-1:z;if(allOdd)odd.push(h);
  }
  let pairs=0,trades=0,affineTrades=0;
  for(let m=0;m<odd.length;m++)for(let j=m;j<odd.length;j++){
    const p=odd[m],q=odd[j],mask=p^q,d=pop(mask);pairs++;
    const adj=face.reduce((s,[f,op1,op2])=>s+((pop(mask&f)===2 && (mask&f)!==op1 && (mask&f)!==op2)?1:0),0);
    for(let flip=mask;;flip=(flip-1)&mask){
      const a=p^flip,b=q^flip;
      if(holes[a]>=0 && holes[b]>=0){
        const diff=Math.max(0,holes[a]+holes[b]-adj);
        check(4*diff*diff<=2*d*d);
        trades++;if(adj===0)affineTrades++;
      }
      if(flip===0)break;
    }
  }
  return {oddGraphs:odd.length,unorderedPairs:pairs,eligibleTrades:trades,zeroCurvatureTrades:affineTrades};
}
const receipt={schema:1,cases:[2,3,4,5,6].map(inspect),translatedFamily:[2,3,4,5].map(twoTranslate),oddTrades:tradesThree()};
console.log(JSON.stringify(receipt,null,2));
