// Independent finite stress tests for the split fourth-root valuation proof.
// All imaged site pairs and all orbit counts are recomputed from coordinates.
function encoded(p,x,y) { return ((x%p+p)%p)*p+(y%p+p)%p; }
function difference(p,a,b) {return encoded(p,Math.floor(a/p)-Math.floor(b/p),a%p-b%p);}
function diffCount(p,C) {
  const seen=new Set([0]);
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++) {
    seen.add(difference(p,C[i],C[j]));seen.add(difference(p,C[j],C[i]));
  }
  return seen.size;
}
function ordinarySets(p,c) {
  // An invertible affine map takes any ordered noncollinear triple to these three sites.
  const anchors=[0,p,1], free=Array.from({length:p*p},(_,i)=>i).filter(i=>!anchors.includes(i));
  const hist={}, C=anchors.slice();
  const visit=start=>{
    if(C.length===c) {
      const d=diffCount(p,C); if(d<=2*c+1)throw Error("difference lemma");
      hist[d]=(hist[d]||0)+1; return;
    }
    for(let i=start;i<=free.length-(c-C.length);i++) {C.push(free[i]);visit(i+1);C.pop();}
  };
  visit(0);
  return {p,c,tables:Object.values(hist).reduce((a,b)=>a+b,0),minimum:+Object.keys(hist)[0],histogram:hist};
}
function orbits(p,j,C) {
  const orbit=new Set();
  for(let a=0;a<C.length;a++)for(let b=0;b<a;b++) {
    const z=difference(p,C[a],C[b]),x=Math.floor(z/p),y=z%p;
    orbit.add(Math.min(z,encoded(p,-x,-y),encoded(p,j*x,-j*y),encoded(p,-j*x,j*y)));
  }
  return orbit.size;
}
function allFunctions() {
  const p=5,j=2, result={partial_functions:0,partial_permutations:0,double_markings:0,
    complete_rich_markings:0,repeated_y_functions:0,noncollinear_horizontal_checks:0};
  for(let code=0;code<6**5;code++) {
    let left=code;const S=[];
    for(let x=0;x<5;x++) {const digit=left%6;left=Math.floor(left/6);if(digit<5)S.push(5*x+digit);}
    result.partial_functions++;
    const c=S.length, ys=S.map(z=>z%5), k=orbits(p,j,S);
    const C=S.map(z=>[Math.floor(z/p),z%p]);
    let line=true;
    if(c>=3) {
      const [a,b]=C[0],[x,y]=C[1];
      line=C.every(([u,v])=>((x-a)*(v-b)-(y-b)*(u-a))%p===0);
    }
    if(new Set(ys).size!==c) {
      result.repeated_y_functions++;
      // At p=5 each horizontal nonzero vector is in the single common fourth-root orbit.
      if(c>=5&&!line) {
        if(2*(k-1)<c-1)throw Error("horizontal diameter exception");
        result.noncollinear_horizontal_checks++;
      }
      if(line&&c>=2&&new Set(ys).size!==1)throw Error("collinear repeated-y pattern");
      continue;
    }
    result.partial_permutations++;
    if(k<Math.floor(c/2)||(c>=3&&c%2&&k===Math.floor(c/2)&&!(c===p&&line)))
      throw Error("partial permutation orbit count");
    for(let mask=0;mask<2**c;mask++) {
      const T=S.filter((_,i)=>(mask>>i)&1),t=T.length,n=c+t,E=n*(n-1)/2-t;
      const bank=k+orbits(p,j,T); result.double_markings++;
      if(E>n*bank) {
        if(!(c===p&&line&&t===1&&p-2>bank))throw Error("unclassified doubled survivor");
        result.complete_rich_markings++;
      }
    }
  }
  return result;
}
function ferrers(limit) {
  const result={max_population:limit,diagrams:0,tight:0};
  function fill(n,rest,ceiling,heights) {
    if(rest===0) {
      if(heights.length<2||heights[0]<2)return;
      const cols=Array(2*heights.length-1).fill(0);
      for(let a=0;a<heights.length;a++)for(let b=0;b<heights.length;b++)
        cols[a+b]=Math.max(cols[a+b],heights[a]+heights[b]-1);
      const sum=cols.reduce((a,b)=>a+b,0);
      if(sum<3*n-3)throw Error("integer Ferrers bound");
      result.diagrams++;if(sum===3*n-3)result.tight++;return;
    }
    for(let i=Math.min(ceiling,rest);i>0;i--)fill(n,rest-i,i,[...heights,i]);
  }
  for(let n=3;n<=limit;n++)fill(n,n,n,[]);
  return result;
}
function verify() {
  return {source_reviewed:"0d40908950448996336a69ebb09d731fe3c5e7cb",
    difference_examples:[[5,5],[13,5],[13,6],[17,5]].map(([p,c])=>ordinarySets(p,c)),
    ferrers:ferrers(30),prime_five:allFunctions(),
    primitive_three:"x^2+x+1=0 and x=1 in the residue would imply 3=0",
    scope:"Independent exact finite stress tests; the uniform proof is the separate conventional argument."};
}
console.log(JSON.stringify(verify(),null,2));
