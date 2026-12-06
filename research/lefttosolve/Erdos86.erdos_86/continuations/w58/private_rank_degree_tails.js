'use strict';
const assert=require('node:assert/strict');
function pop(x){let s=0;while(x){s++;x&=x-1;}return s;}
function allSubspaces(n){
  const s=new Map([['0',[0]]]);for(const v of s.values())for(let t=1;t<1<<n;t++){
    const a=[...new Set(v.concat(v.map(u=>u^t)))].sort((x,y)=>x-y);
    s.set(a.join(','),a);
  }
  return [...s.values()];
}

function binaryRank(values){
  const basis=new Map();
  for(let a of values)while(a!==0n){
    const bit=a&-a;
    if(!basis.has(bit)){basis.set(bit,a);break;}
    a^=basis.get(bit);
  }
  return basis.size;
}
function monomialCount(d,t){
  let a=1,total=1;
  for(let j=1;j<=Math.min(d,t);j++){a=a*(d-j+1)/j;total+=a;}
  return total;
}

function auditSlices(rows,axes,W,dimW,V,groupData,cell,r,stats){
  const K=V.filter(x=>W.every(c=>pop(c&x)%2===0));
  const high=axes.filter(i=>2*cell.reduce((s,x)=>s+rows[i][x],0)>cell.length);
  if(!high.length)return;
  const origin=cell[0],total=K.length**r,success=axes.map(()=>0);
  for(let code=0;code<total;code++){
    let d=code;const slice=[0],cols=[];
    for(let h=0;h<r;h++){
      const z=K[d%K.length];d=Math.floor(d/K.length);cols.push(z);
      slice.push(...slice.map(y=>y^z));
    }
    const accepting=new Map();
    for(const i of high){
      const {inside,whole}=groupData[i];
      const good=whole.every(u=>inside.includes(u)||cols.some(z=>pop(z&u)%2===1));
      if(!good)continue;
      success[i]++;
      const pattern=slice.map(z=>rows[i][origin^z]);
      assert.ok(2*pattern.reduce((s,a)=>s+a,0)>slice.length);
      const key=pattern.join('');
      if(!accepting.has(key))accepting.set(key,[]);
      accepting.get(key).push(i);
      for(const j of axes)if(inside.every(c=>(c>>j&1)===0)){
        const shifted=slice.map(z=>rows[i][origin^z^(1<<j)]);
        assert.ok(slice.some((_,b)=>shifted.every((v,y)=>v===pattern[y^b])));
        stats.translationMatches++;
      }
    }
    for(const ids of accepting.values()){
      assert.ok(ids.length<=monomialCount(dimW,r)**2);
      for(const [a,i] of ids.entries())for(const j of ids.slice(a+1)){
        assert.ok(groupData[i].inside.some(c=>(c>>j)&1)||groupData[j].inside.some(c=>(c>>i)&1));
        stats.equalTablePairs++;
      }
    }
    stats.slices++;
  }
  for(const i of high){assert.ok(4*success[i]>=total);stats.surjectionBounds++;}
}
function tripleCover(){
  let cases=0;
  for(let r=0;r<=3;r++){
    const N=1<<r;
    for(let h=0;h<2**N;h++){
      if(2*pop(h)<=N)continue;
      for(let a=0;a<N;a++)for(let b=0;b<N;b++){
        let hit=false;
        for(let x=0;x<N;x++)if((h>>x)&(h>>(x^a))&(h>>(x^b))&1){hit=true;break;}
        assert.ok(hit);cases++;
      }
    }
  }
  return cases;
}
function checkCompetition(n,rows,V,axes,spaces,r,stats){
  const periods=rows.map(f=>V.filter(z=>V.every(x=>f[x]===f[x^z])));
  const rowSpaces=periods.map(period=>V.filter(c=>period.every(z=>!(pop(z&c)%2))));
  const Wlists=spaces.map(o=>o.characters);
  const dim=W=>Math.log2(W.length);
  for(let w=0;w<spaces.length;w++){
    const W=Wlists[w],D=dim(W),res=v=>Math.min(...W.map(q=>q^v));
    const residual=rowSpaces.map(S=>[...new Set(S.map(res))]);
    const inside=rowSpaces.map(S=>S.filter(v=>W.includes(v)));
    for(const cell of spaces[w].cells){
      auditSlices(rows,axes,W,D,V,inside.map((u,i)=>({inside:u,whole:rowSpaces[i]})),cell,r,stats);
      const high=axes.filter(i=>2*cell.reduce((s,x)=>s+rows[i][x],0)>cell.length);
      const severe=high.filter(i=>4*cell.reduce((s,x)=>s+rows[i][x],0)>3*cell.length);
      assert.ok(severe.length<=monomialCount(D,r)**2);
      for(const [u,i] of severe.entries())for(const j of severe.slice(u+1)){
        assert.ok(inside[i].some(c=>c>>j&1)||inside[j].some(c=>c>>i&1));
        stats.severePairs++;
      }
      for(let s=0;s<=r;s++){
        const group=high.filter(i=>dim(residual[i])===s);
        if(!group.length)continue;
        const L=monomialCount(D,r-s);
        const M=group.map(i=>group.map(j=>+inside[i].every(c=>!(c>>j&1))));
        const rank=binaryRank(M.map(a=>a.reduce((b,x,k)=>b|(BigInt(x)<<BigInt(k)),0n)));
        assert.ok(rank<=L);stats.groups++;
        const neighbors=M.map((row,a)=>group.filter((_,b)=>a!==b&&row[b]&&M[b][a]));
        for(const [a,i] of group.entries())for(const j of neighbors[a])if(i<j){
          assert.ok(residual[i].some(c=>c!==0&&residual[j].includes(c)));
          stats.mutualPairs++;
        }
        for(let S=1;S<1<<group.length;S++){
          const ids=group.filter((_,b)=>S>>b&1);
          if(ids.every(i=>neighbors[group.indexOf(i)].every(j=>!ids.includes(j)))){
            assert.ok(ids.length<=L*L);stats.independentSets++;
          }
        }
        const maxDeg=Math.max(...neighbors.map(a=>a.length));
        assert.ok((1+maxDeg)*L*L>=group.length);
        if(!maxDeg)continue;
        const a=neighbors.findIndex(c=>c.length===maxDeg),i=group[a];
        const choices=residual[i].filter(c=>c!==0).map(c=>[c,neighbors[a].filter(j=>residual[j].includes(c))]);
        choices.sort((p,q)=>q[1].length-p[1].length);
        const [c,selected]=choices[0];assert.ok(selected.length*(2**s-1)>=maxDeg);
        const highGroups=[0,1].map(bit=>{
          const sub=cell.filter(x=>pop(c&x)%2===bit);
          assert.equal(2*sub.length,cell.length);
          return selected.filter(j=>2*sub.reduce((k,x)=>k+rows[j][x],0)>sub.length);
        });
        const lifted=highGroups[+(highGroups[1].length>highGroups[0].length)];
        assert.ok(lifted.length*2>=selected.length);
        for(const j of lifted){
          assert.equal(new Set(residual[j].map(v=>Math.min(v,res(v^c)))).size,2**(s-1));
          stats.liftedRows++;
        }
        stats.lifts++;
      }
    }
  }
}
function sharpRankOne(t){
  const R=2**t+1,N=R*(R-1)+1,f=[1,...Array(R-1).fill(0)];
  for(let k=R;k<N+R;k++)f.push(f[k-R]^f[k-R+1]);
  for(let k=0;k<R;k++)assert.equal(f[k+N],f[k]);
  const M=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>f[(N+i-j)%N]));
  const bitrow=a=>a.reduce((s,b,k)=>s|(BigInt(b)<<BigInt(k)),0n);
  const ranks=[binaryRank(M.map(bitrow)),binaryRank(M.map(row=>bitrow(row.map(b=>1-b))))];
  assert.equal(ranks[0],R);assert.equal(ranks[1],R+1);
  let pairs=0;
  for(let i=0;i<N;i++){
    assert.equal(M[i][i],1);assert.ok(M[i].includes(0));
    for(let j=i+1;j<N;j++){
      assert.equal(M[i][j]*M[j][i],0);pairs++;
    }
  }
  let tensorPairChecks=0,tensorProbeRank=null;
  if(t===1){
    const size=N*N,coords=Array.from({length:size},(_,x)=>[Math.floor(x/N),x%N]);
    const probes=coords.map(i=>[0,1].map(a=>bitrow(coords.map(j=>1-M[i[a]][j[a]]))));
    for(let i=0;i<size;i++){
      assert.equal(binaryRank(probes[i]),2);
      for(let j=i+1;j<size;j++){
        const flip=probes[i].some(h=>(h>>BigInt(j))&1n)||probes[j].some(h=>(h>>BigInt(i))&1n);
        assert.ok(flip);tensorPairChecks++;
      }
    }
    tensorProbeRank=binaryRank(probes.flat());assert.ok(tensorProbeRank<=2*(R+1));
  }
  return {t,R,N,rankM:ranks[0],allOccupiedCodimension:ranks[1],squareDirectionPairs:pairs,
    ...(tensorProbeRank===null?{}:{rankTwoTensor:{axes:N*N,tensorProbeRank,tensorPairChecks}})};
}

function scan(n){
  const N=1<<n,V=Array.from({length:N},(_,k)=>k),I=V.slice(0,n),idx=I.map(()=>Array(N));
  let count=0;
  for(const i of I)for(const x of V)if(!(x>>i&1))idx[i][x]=idx[i][x^(1<<i)]=count++;
  const squares=[];
  for(const i of I)for(const j of I.slice(i+1))for(const x of V)if(!(x>>i&1)&&!(x>>j&1))
    squares.push([idx[i][x],idx[j][x],idx[i][x^(1<<j)],idx[j][x^(1<<i)]].reduce((s,k)=>s|(1<<k),0));
  const spaces=allSubspaces(n).map(W=>{
    const sig=x=>W.map(c=>pop(c&x)%2).join('');
    const fibers={},classes={};V.forEach(x=>(fibers[sig(x)]||=[]).push(x));I.forEach(i=>(classes[sig(1<<i)]||=[]).push(i));
    return {characters:W,cells:Object.values(fibers),groups:Object.values(classes),d:Math.log2(W.length)};
  });
  const competition={groups:0,mutualPairs:0,independentSets:0,lifts:0,liftedRows:0,severePairs:0,slices:0,surjectionBounds:0,translationMatches:0,equalTablePairs:0};
  let graphs=0,fiberClassChecks=0,rankOneVarianceChecks=0,markedMoments=0;
  for(let h=0;h<(1<<count);h++){
    if(squares.some(s=>(h&s)===s))continue;graphs++;
    const rows=idx.map(v=>v.map(e=>h>>e&1));
    const r=Math.max(...rows.map(f=>n-Math.log2(V.filter(z=>V.every(x=>f[x]===f[x^z])).length)));
    checkCompetition(n,rows,V,I,spaces,r,competition);
    const twiceC=r<=1?1:2; // C0=C1=1/2 and the exact C2 is one.
    for(const W of spaces)for(const cell of W.cells)for(const group of W.groups){
      const sum=group.reduce((k,i)=>k+Math.max(0,2*cell.reduce((a,x)=>a+rows[i][x],0)-cell.length),0);
      assert.ok(sum<=cell.length*twiceC);fiberClassChecks++;
    }
    for(const weight of [I.map(()=>1),I.map(i=>i+1),I.map(i=>+(i>0))]){
      const T=weight.reduce((s,b)=>s+b,0),large=Math.max(...weight);
      const mass=V.map(x=>I.reduce((a,i)=>a+weight[i]*rows[i][x],0)),total=mass.reduce((s,a)=>s+a,0);
      if(r<=1){
        const sumSq=mass.reduce((s,a)=>s+a*a,0);
        assert.ok(4*(N*sumSq-total**2)<=N*N*weight.reduce((s,w)=>s+w*w,0));
        rankOneVarianceChecks++;
      }
      for(let k=0;k<=4;k++){
        const lhs=2*mass.reduce((s,a)=>s+a**(k+1),0);
        const rhs=(T+(2**(r*k))*twiceC*large)*mass.reduce((s,a)=>s+a**k,0);
        assert.ok(lhs<=rhs);markedMoments++;
      }
    }
  }
  return {n,graphs,competition,spaces:spaces.length,fiberClassChecks,rankOneVarianceChecks,markedMoments};
}
function example(n,rank){
  const V=Array.from({length:1<<n},(_,x)=>x),axes=Array.from({length:n},(_,x)=>x);
  // Every row flips across every earlier axis except possibly one common gate;
  // its occupied support lies in a private affine parity halfspace.
  const rows=axes.map(i=>V.map(x=>{
    const earlier=x&((1<<i)-1);
    const ok=!(pop(earlier)%2);
    if(rank===1)return +ok;
    return +(ok&&(i===n-1||!(x>>(n-1)&1)));
  }));
  for(const i of axes)for(const j of axes.slice(i+1))for(const x of V)
    assert.ok(!(rows[i][x]&&rows[j][x]&&rows[i][x^(1<<j)]&&rows[j][x^(1<<i)]));
  const weights=axes.map((_,i)=>1+(i%3)),T=weights.reduce((s,w)=>s+w),large=Math.max(...weights);
  const d=V.map(x=>BigInt(axes.reduce((s,i)=>s+weights[i]*rows[i][x],0)));
  let prev=BigInt(V.length),checks=0;
  for(let k=0;k<8;k++){
    const next=d.reduce((s,z)=>s+z**BigInt(k+1),0n);
    assert.ok(2n*next<=BigInt(T+2**(rank*k)*large*(rank===1?1:2))*prev);
    prev=next;checks++;
  }
  return {n,rank,moments:checks};
}
const exhaustive=[2,3].map(scan),larger=[example(9,1),example(12,2)];
process.stdout.write(JSON.stringify({exhaustive,larger,sharpRankOne:[1,2,3,4].map(sharpRankOne),tripleCoverCases:tripleCover()},null,2)+'\n');
