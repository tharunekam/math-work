function arbitrarySextics(K,extraDen,extraWidth){
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0?-x:x;}
 function bg(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x;}
 function R(x,y){if(y<0n){x=-x;y=-y;}const d=bg(x,y);return[x/d,y/d];}
 function sqrt(x){if(x<0n)return -1n;if(!x)return 0n;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const k=(y+x/y)>>1n;if(k>=y)return y*y===x?y:-1n;y=k;}}
 const patterns=[],qrs=[64,63,65].map(m=>{const s=new Uint8Array(m);for(let i=0;i<m;i++)s[i*i%m]=1;return [m,s];});let shapes=0,rationalPoints=0,fibers=0;
 function shape(xi){const M=xi[5];if(xi.reduce(gcd,0)!==1)return;const rev=xi.map((v,i)=>M-xi[5-i]);let j=0;while(j<6&&xi[j]===rev[j])j++;if(j<6&&xi[j]>rev[j])return;shapes++;const sum=xi.reduce((a,b)=>a+b,0),zs=xi.map(a=>6*a-sum);let poly=[1n];for(const z of zs){const next=Array(poly.length+1).fill(0n);for(let i=0;i<poly.length;i++){next[i+1]+=poly[i];next[i]-=BigInt(z)*poly[i];}poly=next;}
 const[w0,w1,w2,w3,w4]=poly;const A=4n*w2-w4*w4,B=4n*w1-2n*w4*w3,C=4n*w0-w3*w3;if(!A)return;
 const seen=new Set;
 function point(n,d,Y){rationalPoints++;const m=BigInt(n),D=BigInt(d),x=6n*m-BigInt(sum)*D,p=2n*x**3n+w4*x*D*D+w3*D**3n;
 for(const y of new Set([Y,-Y])){const k=p-432n*y;if(!k)continue;const[t,h]=R(4n*k*x+A*D**4n,4n*k*D),key=t+'/'+h;if(seen.has(key))continue;seen.add(key);
 const L=16n*(A*t-B*h)*h,N=-16n*A*t*t+32n*B*t*h+(-16n*C+8n*A*w4)*h*h,S=-16n*B*t*t+(32n*C-8n*A*w4)*t*h+8n*A*w3*h*h,F=A*A*h*h-16n*C*t*t-8n*A*w3*t*h;if(!L)continue;
 if(L*x**3n+N*x*x*D+S*x*D*D+F*D**3n)throw Error('reconstruction');const tmp=N*D+L*x,disc=tmp*tmp-4n*L*(S*D*D+tmp*x),der=3n*L*x*x+2n*N*x*D+S*D*D;if(!disc||!der)continue;fibers++;const sq=sqrt(disc);let roots=null;if(sq>=0n)roots=[R(x,D),R(-tmp+sq,2n*L*D),R(-tmp-sq,2n*L*D)].map(f=>f.map(String));else if(sqrt(L*der)<0n)continue;
 patterns.push({marks:xi.slice(),center:sum,coeff:[w4,w3,A,B,C].map(String),tau:[t,h].map(String),witness:[n,d],roots});
 }}
 for(const n of xi)point(n,1,0n);if(!extraDen)return;
 for(let d=1;d<=extraDen;d++)for(let n=-extraWidth;n<=M*d+extraWidth;n++){if(gcd(n,d)!==1||d===1&&xi.includes(n))continue;const v=xi.map(z=>n-d*z);if(v.filter(a=>a<0).length%2)continue;if(!qrs.every(([m,s])=>s[v.reduce((u,t)=>u*((t%m+m)%m)%m,1)]))continue;const w=sqrt(v.reduce((u,t)=>u*BigInt(t),1n));if(w>=0n)point(n,d,w);}
 }
 function grow(arr){if(arr.length===6){shape(arr);return;}for(let n=arr.at(-1)+1;n<=K-(5-arr.length);n++)grow([...arr,n]);}grow([0]);return {K,extraDen,extraWidth,shapes,rationalPoints,fibers,patterns};}
if(require.main===module){const [K=45,d=0,w=0]=process.argv.slice(2).map(Number);console.log(JSON.stringify(arbitrarySextics(K,d,w),null,2));}
module.exports={arbitrarySextics};
