import fs from 'node:fs';
import {contactEquations, recoverContactDiagram} from './wide-contact.mjs';
import path from 'node:path';

const [topologyFile,output,minOrder,maxOrder,maxLabel,maxPairsArg]=process.argv.slice(2);
const structures=JSON.parse(fs.readFileSync(topologyFile));
const cap=Number(maxLabel),bound=Math.floor(Math.sqrt(cap*(cap+1)*(cap+2)/3));
const seen=new Set(), entries=[], graphs=[];
const modulus=(v,m)=>(v%m+m)%m;
for(let rep=0;rep<structures.length;rep++){
  const [,blob,,original,tiles]=structures[rep];
  const n=tiles.length;if(n<Number(minOrder)||n>Number(maxOrder))continue;
  const poses=tiles.map(t=>t.slice(1)),x=contactEquations(poses,original),d=x.det;
  const b=x.boundary.slice(0,n),q=d-x.boundary[n];
  if(q===0n)continue;
  // Eliminating q*S=sum b_j*e_j gives a congruence for every integral label.
  // Two independent integer linear combinations cheaply screen both orientation halves.
  const D=q<0n?-q:q,mods=[2n*D,2n*d*D,2n*d*D];
  const C=b.map(v=>[v,0n,0n]),want=[0n,0n,0n];
  let prng=20261206n;
  for(let i=0;i<n;i++){
    prng=(1664525n*prng+1013904223n)&0xffffffffn;
    const weights=[BigInt(i+1),prng|1n];
    for(let t=0;t<2;t++)want[t+1]+=weights[t]*q*d;
    for(let j=0;j<n;j++){
      const coefficient=q*x.short[i][j]+x.short[i][n]*b[j];
      for(let t=0;t<2;t++)C[j][t+1]+=weights[t]*coefficient;
    }
  }
  for(const col of C)for(let t=0;t<3;t++){want[t]+=col[t];col[t]=modulus(2n*col[t],mods[t]);}
  const key=s=>(modulus(s[0],mods[0])*mods[1]+modulus(s[1],mods[1]))*mods[2]+modulus(s[2],mods[2]);
  function visit(start,stop,f){
    let u=0n,v=0n,w=0n,mask=0;
    for(let k=0;k<2**(stop-start);k++){
      if(k){const bit=k&-k;mask^=bit;const col=C[start+31-Math.clz32(bit)];
        if(mask&bit){u+=col[0];v+=col[1];w+=col[2];}else{u-=col[0];v-=col[1];w-=col[2];}}
      f(mask,u,v,w);
    }
  }
  const y=contactEquations(poses.map(([a,b,w,h])=>[b,a,h,w]),original);
  const split=Math.floor(n/2), first=new Map();
  visit(0,split,(m,u,v,w)=>{const k=key([u,v,w]);const a=first.get(k);if(a)a.push(m);else first.set(k,[m]);});
  let pairs=0,examined=0,integral=0,physical=0,control=false;
  const couldControl=original<=bound&&tiles.every(t=>t[0]<=cap)&&new Set(tiles.map(t=>t[0])).size===n;
  const oldSigns=tiles.reduce((z,t,i)=>t[3]>t[4]?z+(1n<<BigInt(i)):z,0n);
  const dot=(row,sign)=>row.slice(0,n).reduce((a,c,j)=>a+c*sign[j],0n);
  visit(split,n,(hi,u,v,w)=>{
    const matches=first.get(key([want[0]-u,want[1]-v,want[2]-w]));
    if(!matches)return;
    pairs+=matches.length;
    for(const lo of matches){
      if(examined>=Number(maxPairsArg))break;
      examined++;
      const word=BigInt(lo)+(BigInt(hi)<<BigInt(split));
      const sign=b.map((_,j)=>((word>>BigInt(j))&1n)?1n:-1n),numer=dot(b,sign);
      if(numer%q)throw Error('exterior congruence lost');
      const S=numer/q;
      if(S<2n||S>BigInt(bound)||S%2n)continue;
      const ids=[];
      for(const row of x.short){
        const value=row[n]*S+dot(row,sign)-d;
        if(value<=0n||value%(2n*d)||value>2n*d*BigInt(cap))break;
        ids.push(Number(value/(2n*d)));
      }
      if(ids.length!==n||new Set(ids).size!==n)continue;
      integral++;
      const side=Number(S), mask=ids.reduce((a,k)=>a|1n<<BigInt(k-1),0n).toString(16);
      if(word===oldSigns&&side===original)control=true;
      if(seen.has(mask))continue;
      if(ids.reduce((v,k)=>v+k*(k+1),0)!==side*side)continue;
      const board=recoverContactDiagram(poses,original,side,ids,x,y);
      if(!board||board.some((t,j)=>BigInt(t[3]-t[4])!==sign[j]))continue;
      physical++;seen.add(mask);entries.push([mask,side,rep,word.toString(16),original,null,blob]);
    }
  });
  if(couldControl&&examined===pairs&&!control)throw Error('lost original coordinates '+rep);
  graphs.push([rep,n,q.toString(),pairs,examined,integral,physical,couldControl,control]);
}
fs.writeFileSync(output,entries.map(r=>JSON.stringify(r)+'\n').join(''));
const report={min_order:Number(minOrder),max_order:Number(maxOrder),max_label:cap,side_bound:bound,graphs:graphs.length,unique:seen.size,
  pairs:graphs.reduce((z,r)=>z+r[3],0),examined:graphs.reduce((z,r)=>z+r[4],0),truncated:graphs.filter(r=>r[3]>r[4]).length,controls:graphs.filter(r=>r[8]).length,details:graphs};
fs.writeFileSync(output+'.json',JSON.stringify(report)+'\n');delete report.details;console.log(report);
