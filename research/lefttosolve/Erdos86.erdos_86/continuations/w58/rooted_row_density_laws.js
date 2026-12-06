'use strict';

function check(test, name) { if (!test) throw Error(name); }
function pop(x) {
  let s=0;
  while(x) { x &= x-1; s++; }
  return s;
}
function choose(n,k) {
  if(k<0 || k>n) return 0;
  let x=1;
  for(let j=1;j<=k;j++) x=x*(n+1-j)/j;
  return x;
}
function chart(n) {
  const N=2**n, edges=[], number=Array.from({length:n},()=>[]);
  for(let i=0;i<n;i++) for(let x=0;x<N;x++) if(!(x&(1<<i))){
    number[i][x]=edges.length; edges.push([i,x]);
  }
  const faces=Array.from({length:n+1},()=>[]);
  for(let free=1;free<N;free++) for(let at=0;at<N;at++) if(!(free&at)) {
    const axis=[], rows=[];
    for(let i=0;i<n;i++) if(free&(1<<i)) {
      axis.push(i);
      rows.push(edges.map(([j,x],e)=>i===j&&(x&~free)===at?e:-1).filter(e=>e>=0));
    }
    faces[axis.length].push({free,at,axis,rows});
  }
  return {n,N,edges,number,faces};
}
function queryChecks(c, mask, maxNum, maxDen) {
  const {n,N,number}=c;
  if(n===1)return 0;
  let checks=0;
  const retained=e=>typeof mask==='bigint'?Number((mask>>BigInt(e))&1n):(mask>>e)&1;
  for(let rule=0;rule<6;rule++) {
    const records=[];
    let cost=0;
    for(let i=0;i<n;i++) {
      const a=Array.from({length:n},(_,j)=>j).filter(j=>j!==i);
      const leaves=new Map();
      for(let x=0;x<N;x++) if(!(x&(1<<i))) {
        let key='';
        if(rule>0) {
          const bit=(x>>a[0])&1;
          key=String(bit); cost++;
          if(a.length>=2 && (rule===2+bit || rule>=4)) {
            const j=rule===5 && bit && a.length>2 ? a[2]:a[1];
            key+=String((x>>j)&1); cost++;
          }
        }
        const leaf=leaves.get(key)??[0,0];
        leaf[0]++; leaf[1]+=retained(number[i][x]);leaves.set(key,leaf);
      }
      records.push(...leaves.values());
    }
    for(let m=1;m<=n;m++) for(let k=1;k<=m && k<maxNum.length;k++) {
      const den=maxDen[k],num=maxNum[k];
      const positive=records.reduce((s,[count,ret])=>s+Math.max(0,den*ret-num*count),0);
      check(positive*m*(n-1) <= (den-num)*(k-1)*n*(N/2)*(n-1) +
        den*(m-1)*m*cost,'adaptive posterior bound');
      checks++;
    }
  }
  return checks;
}
function census() {
  const cases=[], maxNum=[0], maxDen=[1];
  let faceLaws=0, extractions=0, formulas=0, noiseTests=0, adaptiveTests=0;
  for(let n=1;n<=3;n++) {
    const c=chart(n), E=c.edges.length, L=c.N/2, good=[];
    const squares=c.faces[2]??[];
    for(let a=0;a<2**E;a++) if(squares.every(f=>f.rows.flat().some(e=>!((a>>e)&1))))good.push(a);
    maxNum[n]=Math.max(...good.map(pop));maxDen[n]=E;
    for(const a of good) {
      adaptiveTests+=queryChecks(c,a,maxNum,maxDen);
      const edges=pop(a), power=Array(n).fill(0);
      for(let i=0;i<n;i++) for(let s=0;s<c.N;s++) if(!(s&(1<<i))) {
        let w=0;
        for(let x=0;x<c.N;x++) if(!(x&(1<<i)) && ((a>>c.number[i][x])&1))
          w+=pop(s&x)%2?-1:1;
        power[pop(s)]+=w*w;
      }
      let joint=0;
      for(let i=0;i<n;i++) for(let x=0;x<c.N;x++) if(!(x&(1<<i))&&((a>>c.number[i][x])&1))
        for(let y=0;y<c.N;y++) if(!(y&(1<<i))&&((a>>c.number[i][y])&1))
          joint+=3**(n-1-pop(x^y));
      check(joint*L===power.reduce((z,w,s)=>z+2**(2*(n-1)-s)*w,0),'noise covariance');
      noiseTests++;
      for(let m=1;m<=n;m++) {
        const l=2**(m-1), data=c.faces[m].map(f=>
          f.rows.map(row=>row.reduce((sum,e)=>sum+((a>>e)&1),0)));
        const vals=data.flat(), count=vals.length;
        const first=vals.reduce((x,y)=>x+y,0), second=vals.reduce((x,y)=>x+y*y,0);
        check(first*E===edges*count*l,'first moment');
        const charSum=power.reduce((x,w,s)=>x+choose(n-1-s,m-1)*w,0);
        check(second*n*L*L*choose(n-1,m-1)===charSum*count*l*l,'Walsh restriction');
        faceLaws++;
        for(let k=1;k<=m;k++) {
          const d=2**(k-1)*k;
          let selected=0, trueBest=0;
          for(const f of c.faces[k]) {
            const num=f.rows.flat().reduce((sum,e)=>sum+((a>>e)&1),0);
            trueBest=Math.max(trueBest,num);
          }
          for(let fi=0;fi<c.faces[m].length;fi++){
            const f=c.faces[m][fi], q=data[fi];
            const top=f.axis.map((i,r)=>[i,q[r]]).sort((a,b)=>b[1]-a[1]).slice(0,k)
              .reduce((sum,z)=>sum+(1<<z[0]),0);
            for(const sub of c.faces[k]) if(sub.free===top&&(sub.at&~f.free)===f.at) {
              selected=Math.max(selected,sub.rows.flat().reduce((sum,e)=>sum+((a>>e)&1),0));
            }
          }
          check(selected<=trueBest,'attained face');
          for(const [v,den] of [[maxNum[k],maxDen[k]],[trueBest,d],[selected,d]]) {
            const exceptional=vals.filter(z=>z*den>v*l).length;
            check(exceptional*m <= count*(k-1),'marked tail');
            check(second*den*E*m <=
              count*l*l*(v*edges*m+(den-v)*(k-1)*E),'second moment bound');
            formulas++;
          }
          extractions++;
        }
      }
    }
    cases.push({n,graphs:good.length,maximumEdges:maxNum[n]});
  }
  adaptiveTests+=queryChecks(chart(4),0xe7dbe77en,maxNum,maxDen);
  return {cases,markedFaceLaws:faceLaws,extractions,finiteBounds:formulas,noiseTests,adaptiveTests};
}
function selector() {
  let gates=0, rowChecks=0;
  for(let ell=1;ell<=3;ell++) {
    const size=2**ell, n=ell+3;
    for(let gate=0;gate<2**size;gate++) {
      const w=pop(gate);
      for(let i=0;i<3;i++) {
        let sumSq=0;
        const base=Array.from({length:8},(_,x)=>pop(x&((1<<i)-1))%2===0?1:0);
        const baseNum=base.reduce((s,z)=>s+z,0);
        for(let s=1;s<size;s++) {
          let coeff=0;
          for(let x=0;x<2**n;x++) {
            if(!((gate>>(x&(size-1)))&1) || !base[x>>ell])continue;
            coeff+=pop(x&s)%2?-1:1;
          }
          sumSq+=coeff*coeff;
        }
        check(sumSq===baseNum*baseNum*w*(size-w),'selector variance');
        rowChecks++;
      }
      gates++;
    }
  }
  return {gates,rowChecks};
}
console.log(JSON.stringify({cubes:census(),selectors:selector()},null,2));
