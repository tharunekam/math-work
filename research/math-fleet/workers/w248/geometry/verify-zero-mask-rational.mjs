import {readFileSync} from 'node:fs';
const WEIGHTS={"0,-1,-1,-1,-1,-1":[10,16,17,0,0,0,0],"1,-1,-1,-1,-1,-1":[0,0,8,0,1,17,17],"-1,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,1,-1,-1,-1,-1":[0,5,0,13,0,14,11],"1,0,-1,-1,-1,-1":[12,0,0,6,0,17,8],"0,-1,1,-1,-1,-1":[0,6,0,17,0,3,17],"0,-1,-1,1,-1,-1":[4,0,8,14,0,17,0],"0,3,-1,-1,-1,-1":[6,17,0,12,0,0,8],"0,2,-1,-1,-1,-1":[3,9,0,0,14,17,0],"1,3,-1,-1,-1,-1":[8,0,5,1,2,10,17],"2,0,-1,-1,-1,-1":[0,12,0,0,17,14,0],"0,-1,2,-1,-1,-1":[0,14,17,0,12,0,0],"0,-1,-1,2,-1,-1":[0,16,17,0,0,10,0],"0,4,-1,-1,-1,-1":[0,16,3,0,17,7,0],"1,2,-1,-1,-1,-1":[0,0,7,14,5,17,0],"3,0,-1,-1,-1,-1":[9,0,0,17,0,0,17],"0,-1,3,-1,-1,-1":[0,11,17,0,15,0,0],"0,-1,-1,3,-1,-1":[0,3,6,17,0,0,17],"0,5,-1,-1,-1,-1":[6,16,0,0,14,0,7],"4,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,4,-1,-1,-1":[0,16,17,0,3,7,0],"0,-1,-1,4,-1,-1":[7,16,0,13,0,7,0],"5,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,5,-1,-1,-1":[3,16,17,0,0,0,7],"0,-1,-1,5,-1,-1":[0,16,0,17,3,0,7],"1,4,-1,-1,-1,-1":[1,7,1,1,1,17,15],"1,5,-1,-1,-1,-1":[0,7,1,0,1,17,17],"1,-1,0,-1,-1,-1":[11,0,0,0,15,0,17],"-1,0,-1,1,-1,-1":[7,2,17,17,0,0,0],"0,-1,-1,-1,1,-1":[17,2,17,0,7,0,0],"1,-1,3,-1,-1,-1":[1,0,8,0,17,0,17],"-1,0,-1,2,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,2,-1":[5,0,17,0,7,14,0],"1,-1,2,-1,-1,-1":[1,0,8,0,17,17,0],"-1,0,-1,3,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,3,-1":[2,0,17,0,7,0,17],"-1,0,-1,4,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,4,-1":[0,16,17,0,7,3,0],"-1,0,-1,5,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,5,-1":[0,16,17,0,7,0,3],"1,-1,4,-1,-1,-1":[0,7,2,0,0,17,17],"1,-1,5,-1,-1,-1":[0,7,2,0,0,17,17],"1,-1,-1,0,-1,-1":[11,0,0,15,0,17,0],"-1,0,1,-1,-1,-1":[0,0,0,15,17,0,11],"0,-1,-1,-1,-1,1":[3,0,17,7,0,16,0],"1,-1,-1,3,-1,-1":[0,0,17,1,0,8,17],"-1,0,2,-1,-1,-1":[0,0,0,9,17,17,0],"0,-1,-1,-1,-1,2":[0,15,17,7,0,4,0],"1,-1,-1,2,-1,-1":[0,1,17,0,0,17,8],"-1,0,3,-1,-1,-1":[0,0,0,9,17,0,17],"0,-1,-1,-1,-1,3":[0,15,17,7,4,0,0],"-1,0,4,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,-1,4":[0,16,17,7,0,3,0],"-1,0,5,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,-1,5":[0,16,17,7,0,0,3],"1,-1,-1,4,-1,-1":[0,7,2,0,0,17,17],"1,-1,-1,5,-1,-1":[1,7,0,0,1,17,17],"1,-1,-1,-1,0,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,3,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,2,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,4,-1":[1,7,8,0,1,17,9],"1,-1,-1,-1,5,-1":[1,7,8,0,1,17,9],"1,-1,-1,-1,-1,0":[1,0,8,0,0,17,17],"1,-1,-1,-1,-1,3":[0,1,8,0,0,17,17],"1,-1,-1,-1,-1,2":[1,0,8,0,0,17,17],"1,-1,-1,-1,-1,4":[0,7,8,0,0,17,11],"1,-1,-1,-1,-1,5":[0,7,8,0,0,17,11],"-1,0,-1,-1,1,-1":[0,9,7,10,17,0,0],"-1,0,-1,-1,2,-1":[0,2,7,17,17,0,0],"-1,0,-1,-1,3,-1":[0,2,7,17,17,0,0],"-1,0,-1,-1,4,-1":[0,9,7,17,10,0,0],"-1,0,-1,-1,5,-1":[0,9,7,17,10,0,0],"-1,0,-1,-1,-1,1":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,2":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,3":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,4":[0,9,7,17,10,0,0],"-1,0,-1,-1,-1,5":[0,9,7,17,10,0,0],"-1,1,-1,-1,-1,-1":[0,0,0,17,17,9,0],"2,1,-1,-1,-1,-1":[0,0,0,9,17,17,0],"3,1,-1,-1,-1,-1":[0,0,0,9,17,0,17],"4,1,-1,-1,-1,-1":[7,0,0,17,17,2,0],"5,1,-1,-1,-1,-1":[7,0,0,17,17,2,0],"-1,1,-1,0,-1,-1":[0,10,0,17,0,8,8],"-1,1,-1,2,-1,-1":[0,0,0,17,9,17,0],"-1,1,-1,3,-1,-1":[0,0,0,17,17,0,9],"-1,1,-1,4,-1,-1":[6,0,0,17,17,3,0],"-1,1,-1,5,-1,-1":[6,0,0,17,17,3,0],"-1,1,0,-1,-1,-1":[17,9,0,0,17,0,0],"-1,1,2,-1,-1,-1":[0,0,0,17,17,9,0],"-1,1,3,-1,-1,-1":[0,0,0,17,17,8,1],"-1,1,4,-1,-1,-1":[6,0,0,17,17,3,0],"-1,1,5,-1,-1,-1":[8,0,0,17,17,1,0],"-1,1,-1,-1,0,-1":[0,0,0,0,17,17,9],"-1,1,-1,-1,2,-1":[7,0,0,17,17,2,0],"-1,1,-1,-1,3,-1":[7,0,0,17,17,2,0],"-1,1,-1,-1,4,-1":[0,0,0,17,17,9,0],"-1,1,-1,-1,5,-1":[0,0,0,17,17,9,0],"-1,1,-1,-1,-1,0":[7,0,0,17,7,12,0],"-1,1,-1,-1,-1,2":[7,0,0,17,17,2,0],"-1,1,-1,-1,-1,3":[7,0,0,17,17,2,0],"-1,1,-1,-1,-1,4":[0,0,0,17,17,9,0],"-1,1,-1,-1,-1,5":[0,0,0,17,17,9,0]};
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
function reduced(a,b){if(!b)return "1/0";const d=gcd(a,b)*(b<0?-1:1);return (a/d)+"/"+(b/d);}
const extended=(p,g)=>{const[a,b]=p.split('/').map(Number);if(g===0)return p;if(g===1)return reduced(-b,a);return reduced(a+(g===2?b:-b),b);};
const step=S=>[...new Set([...S,...S.flatMap(x=>[1,2,3].map(g=>extended(x,g)))])];
const source=step(step(["1/0","0/1"])),target=step(source),outer=step(target),ops=[[0,0],[1,0],[0,1],[0,2],[0,3],[2,0],[3,0]],inv=x=>x===2?3:x===3?2:x;
const index=new Map(source.map((x,i)=>[x,i]));let observed=new Set(),rows=new Set(),maxDemand=0,lowCount=0,minSupply=Infinity;
function visit(pairs){let demand=0,terms=[];
for(const [i,[l,r]] of ops.entries()){let z=Array(source.length).fill(-1),eligible=false;
for(const [a,b] of pairs){const x=index.get(extended(a,r)),y=index.get(extended(b,inv(l)));if(x!==undefined&&y!==undefined){z[x]=y;if(x<2&&y<2)eligible=true;}}
if(eligible){const k=z.join(',');if(!(k in WEIGHTS))throw Error('unlisted source type '+k);observed.add(k);demand+=WEIGHTS[k][i];terms.push(k+'@'+i);}}
if(terms.length)rows.add(terms.sort().join(';'));maxDemand=Math.max(maxDemand,demand);if(demand>17)throw Error('overloaded target '+pairs);
}
for(let i=0;i<target.length;i++)for(let j=0;j<target.length;j++){visit([[target[i],target[j]]]);for(let h=i+1;h<target.length;h++)for(let k=0;k<target.length;k++)if(j!==k)visit([[target[i],target[j]],[target[h],target[k]]]);}
for(let [k,row]of Object.entries(WEIGHTS)){if(!observed.has(k)||row.length!==7||row.some(x=>!Number.isInteger(x)||x<0))throw Error('bad weights');let v=row.reduce((a,b)=>a+b,0);minSupply=Math.min(minSupply,v);if(v<43)throw Error('underfunded source '+k);}
const pairs=outer.map(x=>x.split('/').map(Number));
const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
function frame(x,y,z){const l=det(z,y),r=det(x,z);return [l*x[0],r*y[0],l*x[1],r*y[1]];}
function transform(X,Y){const [a,b,c,d]=frame(...X),[e,f,g,h]=frame(...Y);
let M=[e*d-f*c,-e*b+f*a,g*d-h*c,-g*b+h*a],G=M.reduce((d,x)=>gcd(d,x),0)*(M.find(x=>x)<0?-1:1);
return M.map(x=>x/G);}
const exceptional=new Map();for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let i=0;i<pairs.length;i++)if(i!==a)for(let j=i+1;j<pairs.length;j++)if(j!==a)for(let k=0;k<pairs.length;k++)if(k!==b)for(let l=0;l<pairs.length;l++)if(l!==b&&l!==k){let v=transform([pairs[a],pairs[i],pairs[j]],[pairs[b],pairs[k],pairs[l]]);
if(v.every(x=>x!==0)||v[0]*v[3]===v[1]*v[2])throw Error('bad interpolation');exceptional.set(v.join(','),v);}
let maxEntry=0,maxDet=0;for(const v of exceptional.values()){maxEntry=Math.max(maxEntry,...v.map(Math.abs));maxDet=Math.max(maxDet,Math.abs(v[0]*v[3]-v[1]*v[2]));}
const distinctBounds=[];for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++)distinctBounds.push(Math.abs(det(pairs[i],pairs[j])));
function normalizeM(m){const k=m.reduce((d,x)=>gcd(d,x),0)*(m.find(x=>x)<0?-1:1);return m.map(x=>x/k);}
function markMove(M,j){const[a,b,c,d]=M;return normalizeM([[a,b,c,d],[-c,-d,a,b],[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]][j]);}
const reverseOp=[0,1,2,4,3,6,5],sourcePairs=source.map(x=>x.split('/').map(Number)),sourceIndex=new Map(source.map((v,i)=>[v,i]));
function rationalType(M){const[a,b,c,d]=M;return sourcePairs.map(([u,v])=>sourceIndex.get(reduced(a*u+b*v,c*u+d*v))??-1).join(',');}
function verifyPatch(lines){
  const XT=[...exceptional.values()].sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]);
  if(lines.length!==XT.length)throw Error('wrong number of source rows');
  const chars='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_',outside=new Map(),claimed=new Map(),allY=new Map();let maxMagnitude=0,total=0;
  for(let i=0;i<XT.length;i++){
    const M=XT[i],row=lines[i];if(row.length!==7)throw Error('bad line');let load=0;
    for(let j=0;j<7;j++){
      const flow=chars.indexOf(row[j]);if(flow<0||flow>43)throw Error('illegal edge amount');
      const y=markMove(M,j),key=y.join(',');allY.set(key,y);claimed.set(key,(claimed.get(key)??0)+flow);load+=flow;
    }
    if(load!==86)throw Error('unfunded source '+i);total+=load;
  }
  let maximumTotalLoad=0;
  for(const[key,y]of allY){let absolute=claimed.get(key);
    for(let j=0;j<7;j++){const x=markMove(y,reverseOp[j]),k=x.join(',');
      maxMagnitude=Math.max(maxMagnitude,...x.map(Math.abs));
      if(!x.includes(0)||exceptional.has(k))continue;
      let row=outside.get(k);
      if(!row){row=WEIGHTS[rationalType(x)];if(!row)throw Error('missing exterior type');outside.set(k,row)}
      absolute+=2*row[j];
    }
    if(absolute>43)throw Error('overloaded destination '+key);
    maximumTotalLoad=Math.max(maximumTotalLoad,absolute);
  }
  return {genericTypes:observed.size,genericTargetRows:rows.size,minimumGenericSupply:minSupply,
    maximumGenericLoad:maxDemand,exceptionalSources:XT.length,patchTargets:allY.size,exteriorGenericSources:outside.size,
    totalCertifiedTokens:total,maximumCombinedLoad:maximumTotalLoad,denominator:43,
    maximumEntry:maxMagnitude,primeThreshold:2*maxMagnitude*maxMagnitude};
}

const files=Array.from({length:8},(_,i)=>new URL('./zero-mask-patch/part-'+i+'.txt',import.meta.url));
const lines=files.map(p=>readFileSync(p,'utf8')).join('').trimEnd().split('\n');
console.log(JSON.stringify(verifyPatch(lines),null,2));
