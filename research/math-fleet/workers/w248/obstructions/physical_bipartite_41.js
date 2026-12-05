function matrixSphereCensus(phaseMod,quotientSign) {
  const p=41,p4=p**4, mod=x=>(x%p+p)%p, pack=(a,b,c,d)=>((a*p+b)*p+c)*p+d;
  const one=[1,0,0,1],S=[0,40,1,0],U=[1,12,11,10];
  const inv=([a,b,c,d])=>[d,mod(-b),mod(-c),a];
  const moves=[[1,S],[-1,inv(S)],[1,U],[-1,inv(U)]];
  const encode=(j,mat)=>{let k=pack(...mat);if(quotientSign)k=Math.min(k,pack(...mat.map(x=>mod(-x))));return ((j%phaseMod+phaseMod)%phaseMod)*p4+k;};
  const decode=id=>{let j=Math.floor(id/p4),k=id%p4;return [j,[Math.floor(k/p**3),Math.floor(k/p**2)%p,Math.floor(k/p)%p,k%p]];};
  const right=(id,move)=>{const [j,[a,b,c,d]]=decode(id),[v,[A,B,C,D]]=move;return encode(j+v,[mod(a*A+b*C),mod(a*B+b*D),mod(c*A+d*C),mod(c*B+d*D)]);};
  const expected=phaseMod*p*(p*p-1)/(quotientSign?2:1),queue=new Uint32Array(expected),dist=new Uint8Array(phaseMod*p4);
  const root=encode(0,one);dist[root]=1;queue[0]=root;let head=0,tail=1;const spheres=[];
  while(head<tail){const top=tail;spheres.push(tail-head);while(head<top){const g=queue[head++];for(const v of moves){const h=right(g,v);if(dist[h]===0){dist[h]=dist[g]+1;queue[tail++]=h;}}}}
  if(tail!==expected)throw Error("generation");
  const minima=spheres.map(x=>0),maxima=spheres.map(x=>0);
  for(const g of queue){const d=dist[g]-1; const ds=moves.map(v=>dist[right(g,v)]-1);
    if(phaseMod%2===0 && (Math.floor(g/p4)%2!==d%2||ds.some(h=>Math.abs(d-h)!==1)))throw Error("bipartition");
    if(ds.some(h=>Math.abs(d-h)>1)||(d>0&&!ds.some(h=>h===d-1)))throw Error("distance certificate");
    if(ds[2]===d+1&&ds[3]===d+1)minima[d]++;
    if(ds[2]===d-1&&ds[3]===d-1)maxima[d]++;
  }
  const center=right(right(root,moves[0]),moves[0]);let x=root;
  for(let i=0;i<3;i++)x=right(right(x,moves[0]),moves[2]);if(x!==center)throw Error("central relation");
  function order(move){let x=right(root,move),k=1;while(x!==root){x=right(x,move);k++;}return k;}
  const r={phaseMod,quotientSign,order:expected,S_order:order(moves[0]),U_order:order(moves[2]),central_square:decode(center),spheres,minima,maxima};
  if(phaseMod%2===0){let last=0;const A=[];for(const x of spheres){last=x-last;A.push(last);}if(A.pop()!==0||A.some(y=>y<0))throw Error("matching");
    for(let i=0;i<spheres.length-1;i++)if(spheres[i+1]-spheres[i]!==minima[i]-maxima[i]+minima[i+1]-maxima[i+1])throw Error("flux");r.A=A;}
  return r;
}

const cases=[[2,false],[4,true],[2,true],[1,false],[1,true]];
console.log(JSON.stringify(cases.map(([m,q])=>matrixSphereCensus(m,q)),null,2));
