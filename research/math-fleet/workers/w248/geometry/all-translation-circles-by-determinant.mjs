function normCeil(k) {const a=13481n**BigInt(k),b=10000n**BigInt(k);return Number((a+b-1n)/b);}
function boundedPositive(a,b,c,d,l,r,limit){
 let score=0,firstL=false,lastL=-1;
 while(a!==1||b!==0||c!==0||d!==1){let k;
  if(b>=a&&d>=c){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=a*k;d-=c*k;score+=k;firstL=false;}
  else if(a>=b&&c>=d){k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=b*k;c-=d*k;score+=k+2;firstL=true;}
  else throw Error("bad positive word");
  if(k<1||!Number.isFinite(k))throw Error("bad run");
  if(lastL===-1)lastL=firstL?1:0;
  if(score>limit+2)return limit+1;
 }
 if(lastL===-1)return l===r?0:1;
 return score+l*(firstL?-1:1)+r*(lastL?-1:1);
}
function boundedLength(a,b,c,d,limit){
 for(let l=0;l<2;l++){for(let r=0;r<2;r++){if(a>=0&&b>=0&&c>=0&&d>=0)return boundedPositive(a,b,c,d,l,r,limit);
  if(a<=0&&b<=0&&c<=0&&d<=0)return boundedPositive(-a,-b,-c,-d,l,r,limit);
  [a,b,c,d]=[b,-a,d,-c];}
  [a,b,c,d]=[-c,-d,a,b];}
 throw Error("no positive orientation");
}
function inverseMod(a,n){if(n===1)return 0;let t=0,k=1,r=n,s=(a%n+n)%n;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[t,k]=[k,t-q*k];}return r===1?(t%n+n)%n:-1;}
function allTranslationCircle(m,cut,lane=0,lanes=1){
 if(!Number.isInteger(m)||m<=2||!Number.isInteger(cut)||cut<0||!Number.isInteger(lanes)||lanes<1||lane<0||lane>=lanes)throw Error("arguments");
 const H=normCeil(cut+1),Tr=normCeil(cut)+1,X=Math.floor((H+1)/m),Cmax=Math.floor(H/m);
 if(!Number.isSafeInteger(2*H*Cmax))throw Error("exact integer search bound exceeded");
 const mod=(v,n)=>(v%n+n)%n, pos=new Uint8Array(m).fill(255),neg=new Uint8Array(m).fill(255),rot=new Uint8Array(m).fill(255);let pairs=0,matrices=0,accepted=0;
 const improve=(a,k,v)=>{if(v<a[k])a[k]=v;const j=(m-k)%m;if(v<a[j])a[j]=v;};
 if(!lane)for(let d=0;d<=Math.min(cut,Math.floor(m/2));d++){improve(pos,d,d);if(d+2<=cut)improve(neg,d,d+2);if(d+1<cut)improve(rot,d,d+1);}
 for(let c=1;c<=Cmax;c++){if(c%lanes!==lane)continue;const C=m*c;
  const xMax=Math.min(X,Math.ceil((Math.sqrt(1+H*C)+1)/m)),invs=new Int32Array(c).fill(-2);
  for(let x=-xMax;x<=xMax;x++){const a=1+m*x;if(Math.abs(a)>H)continue;
   const resid=mod(a,c);let inv=invs[resid];if(inv===-2)invs[resid]=inv=c===1?0:inverseMod(resid,c);if(inv<0)continue;pairs++;
   const t1=(-H*c-x)/a,t2=(H*c-x)/a,lo=Math.ceil(Math.max((-H-1)/m,(-Tr-2)/m-x,Math.min(t1,t2))),hi=Math.floor(Math.min((H-1)/m,(Tr-2)/m-x,Math.max(t1,t2)));
   if(lo>hi)continue;const root=mod(-x*inv,c);
   for(let y=lo+mod(root-lo,c);y<=hi;y+=c){const d=1+m*y;if(Math.abs(d)<Math.abs(a))continue;const b=(x+a*y)/c;if(!Number.isSafeInteger(b)||Math.abs(b)>H||Math.abs(a+d)>Tr)throw Error("Borel lattice range");
    matrices++;const h=boundedLength(a,b,C,d,cut);if(h>cut)continue;accepted++;
    const k=mod(b,m);improve(pos,k,h);improve(neg,k,h);
    if(h-1<cut&&((h-1)<rot[k]||(h-1)<rot[(m-k)%m])){let z=boundedLength(b,-a,d,-C,cut-1);
     if(a!==d&&z>h-1)z=Math.min(z,boundedLength(b,-d,a,-C,cut-1));if(z<cut)improve(rot,k,z);}
   }
  }
 }
 return {m,cut,lane,lanes,entryBound:H,traceBound:Tr,maxC:Cmax,pairs,matrices,accepted,pos:[...pos],neg:[...neg],rot:[...rot]};
}
function translationBFS(m){
 const r=v=>(v%m+m)%m,enc=([a,b,c,d])=>((r(a)*m+r(b))*m+r(c))*m+r(d),dec=id=>{let d=id%m;id=(id-d)/m;let c=id%m;id=(id-c)/m;return [(id-id%m)/m,id%m,c,d];};
 const I=enc([1,0,0,1]),pts=[I],dist=new Map([[I,0]]);for(let j=0;j<pts.length;j++){const k=pts[j],[a,b,c,d]=dec(k),v=dist.get(k)+1;for(const A of [[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]]){const h=enc(A);if(dist.has(h))continue;dist.set(h,v);pts.push(h);}}
 const pos=[],neg=[],rot=[];for(let k=0;k<m;k++){pos.push(dist.get(enc([1,k,0,1])));neg.push(dist.get(enc([-1,-k,0,-1])));rot.push(dist.get(enc([k,-1,1,0])));}
 return {vertices:dist.size,pos,neg,rot};
}
function compactTranslationLane(v){const digits="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz%&*+@";const enc=A=>A.map(x=>x===255?"~":digits[x]??(()=>{throw Error("distance encoding");})()).join("");return {...v,pos:enc(v.pos),neg:enc(v.neg),rot:enc(v.rot)};}

if(process.argv[2]==="--small"){for(const m of [4,5,8,13,16,27,32,47,64]){const a=translationBFS(m),R=1+Math.max(...a.pos,...a.neg,...a.rot),b=allTranslationCircle(m,R);for(const k of ["pos","neg","rot"])if(a[k].join()!==b[k].join())throw Error("physical BFS disagrees at "+m+" "+k);console.log(JSON.stringify({m,R,vertices:a.vertices}));}}
else{const [m,R,lane,lanes]=process.argv.slice(2).map(Number);console.log(JSON.stringify(compactTranslationLane(allTranslationCircle(m,R,lane,lanes))));}
