"use strict";
function independentProfiles(){const out=[];function put(w,remaining,ls){if(w===10){if(!remaining)out.push(ls);return;}for(let u=1;u<=16&&u<=remaining;u*=2)if((315*u)%w===0)put(w+1,remaining-u,[...ls,315*u/w]);}put(1,32,[]);return out;}
function verifyKraft(doc){
 const expected=new Set(independentProfiles().map(p=>p.join(","))),seen=new Set,maskData=doc.masks.map(s=>{const v=BigInt("0x"+s),spt=[];for(let i=0,x=v;x;i++,x>>=1n)if(x&1n)spt.push(i);return {v,spt};});let tests=0,min=Infinity,max=0;
 function add(a,b){return[a[0]^b[0],a[1]^b[1]^(a[0]&b[0])];}
 function block(q,w,m){let z=[0n,0n],a=q,step=w,shift=0;while(m){if(m&1){z=add(z,[a[0]<<BigInt(shift),a[1]<<BigInt(shift)]);shift+=step;}m>>=1;if(m){a=add(a,[a[0]<<BigInt(step),a[1]<<BigInt(step)]);step*=2;}}return z;}
 const prod=(p,omit)=>p.reduce((v,l,j)=>j===omit?v:block(v,j+1,l),[1n,0n]);
 for(let [p,id] of doc.profiles){const name=p.join(",");if(!expected.has(name)||seen.has(name))throw Error("misdeclared profile");seen.add(name);const{v,spt}=maskData[id],H=spt.at(-1),b=prod(p,-1);min=Math.min(min,H);max=Math.max(max,H);
 if(v&b[0])throw Error("dual uses odd output");let rhs=0;for(let n of spt)rhs^=Number((b[1]>>BigInt(n))&1n);if(rhs!==1)throw Error("bad constant");
 for(let i=0;i<9;i++){const q=prod(p,i)[0];let f=0n,R=0n;for(let n of spt)f^=q<<BigInt(H-n);for(let d=i+1;d<=H&&d<(i+1)*p[i];d+=i+1)R|=1n<<BigInt(H-d);if(f&R)throw Error("nonzero signed-block column");tests+=p[i]-1;}
 }
 if(seen.size!==expected.size)throw Error("incomplete coverage");return{profiles:seen.size,dual_masks:maskData.length,min_degree:min,max_degree:max,variable_columns:tests};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verifyKraft(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")))));
