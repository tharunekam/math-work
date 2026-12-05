function search(){
 let seed=617132;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
 const prime=x=>x>=2&&Array.from({length:Math.floor(Math.sqrt(x))-1},(_,i)=>i+2).every(d=>x%d!==0);
 const blocks=[[5,13],[29,61],[101,241],[401,997]].map(([lo,hi])=>Array.from({length:hi-lo+1},(_,i)=>lo+i).filter(p=>p%4===1&&prime(p)));
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let all=[];
 for(const [R,d,minBlocks,tries] of [[8,29,1,600],[12,65,1,900],[16,101,1,900],[24,145,1,700],[16,145,2,900],[24,145,2,700],[28,257,2,500]]){
  const P=[];for(let x=1;x<=2*R;x+=2)for(let y=1-2*R;y<=2*R;y+=2)if(x*x+y*y<=4*R*R)P.push([x,y]);
  const M=P.length,max=4*R*R,w=new Int32Array(max+1),hits=new Int8Array(max+1);
  for(let s=1;s<=max;s++){let v=1,h=0;for(const block of blocks){let prod=1;for(const p of block)if(s%p===0)prod*=p;v*=prod;h+=+(prod>1)}w[s]=v;hits[s]=h}
  const pair=Array.from({length:M},()=>new Int32Array(M*2)),neighbors=Array.from({length:M},()=>[]);
  for(let a=0;a<M;a++)for(let b=a+1;b<M;b++){let [x,y]=P[a],[u,v]=P[b],s=((x-u)**2+(y-v)**2)/4,t=((x+u)**2+(y+v)**2)/4;if(w[s]>=d&&w[t]>=d&&hits[s]>=minBlocks&&hits[t]>=minBlocks){pair[a][2*b]=pair[b][2*a]=s;pair[a][2*b+1]=pair[b][2*a+1]=t;neighbors[a].push(b);neighbors[b].push(a)}}
  let best={},bestMixed={},evaluated=0;
  function record(A,B){let S=[...new Set(A.flatMap(a=>B.flatMap(b=>[pair[a][2*b],pair[a][2*b+1]])))].sort((a,b)=>a-b),needed=blocks.map(block=>S.some(s=>{let p=block.reduce((v,p)=>s%p===0?v*p:v,1);return w[s]/p<d||hits[s]-(p>1)<minBlocks})),n=A.length*2,k=S.length,conv=I=>I.flatMap(i=>[P[i],P[i].map(v=>-v)]).map(z=>z.map(v=>(v+1)/2)),z={n,k,A:conv(A),B:conv(B),S,gcd:S.reduce(gcd,0),needed};evaluated++;if(!best[n]||k<best[n].k)best[n]=z;if(z.gcd===1&&needed.filter(Boolean).length>=3&&(!bestMixed[n]||k<bestMixed[n].k))bestMixed[n]=z}
  for(let j=0;j<tries;j++){
    let a=Math.floor(rnd()*M),A=[a],C=neighbors[a].slice();
    for(let len=2;len<=12;len++){
      let cands=Array.from({length:Math.min(100,M)},()=>Math.floor(rnd()*M)).filter(a=>!A.includes(a));let bv=-1,bs=-1,inter=[];
      for(const a of cands){let I=C.filter(b=>pair[a][2*b]>0),score=I.length*(0.7+0.6*rnd());if(I.length>=len&&score>bs){bs=score;bv=a;inter=I}}
      if(bv<0)break;A.push(bv);C=inter;if(len<3)continue;
      for(let rep=0;rep<3;rep++){let B=[],U=new Set;while(B.length<len){let bv=-1,bs=Infinity;for(const b of C){if(B.includes(b))continue;let v=new Set;for(const a of A){let s=pair[a][2*b],t=pair[a][2*b+1];if(!U.has(s))v.add(s);if(!U.has(t))v.add(t)}let score=v.size+0.75*rnd();if(score<bs){bs=score;bv=b}}B.push(bv);for(const a of A){U.add(pair[a][2*bv]);U.add(pair[a][2*bv+1])}}record(A,B)}
    }
  }
  all.push({R,d,minBlocks,tries,M,edges:neighbors.reduce((s,N)=>s+N.length,0)/2,evaluated,best,bestMixed});
 }
 return {seed:617132,blocks,all};
}
console.log(JSON.stringify(search(),null,2));
