function localAudit(){
let tests=0,zero=0,ambiguity=0,patterns=0;const failures=[];
const v=(x,p)=>{if(x===0n)return Infinity;let c=0;while(x%p===0n){x/=p;c++}return c};
for(const p0 of [5,13,29]){const p=BigInt(p0);for(let e=2;e<=6;e++)for(let a=0;a<e;a++)for(let b=0;b<e;b++)for(let t=0;t<2;t++)for(let u=1;u<=4;u++)for(let z=1;z<=4;z++)for(let q=1;q<=4;q++)for(let w=1;w<=4;w++){
let x=p**BigInt(e+a)*BigInt(u),y=p**BigInt(a)*BigInt(z);
let X=p**BigInt((t?0:e)+b)*BigInt(q),Y=p**BigInt((t?e:0)+b)*BigInt(w);
let h=v((x-X)*(y-Y),p);tests++;
if(!Number.isFinite(h)){zero++;if(t||a!==b)throw Error("zero");continue}
if(t&&h!==a+b)throw Error("opposite");if(!t&&(h<e+2*Math.min(a,b)||(a!==b&&h!==e+2*Math.min(a,b))))throw Error("same");
let D=h>=a&&h<a+e,S=h>=e+2*a||(h>=e&&h<e+2*a&&(h-e)%2===0);
if(t?!D:!S)throw Error("option");
if(D&&S){ambiguity++;if(!(a>0&&h>=e&&h<e+a&&(h-e)%2===0))throw Error("overlap")}
}}
for(let k=1;k<=5;k++){for(let x=0;x<4**k;x++){let tags=[];for(let i=0;i<k;i++){let s=(x>>(2*i))&3;tags.push(s&1,s>>1,(s&1)^(s>>1))}for(let erased=0;erased<3**k;erased++){let rem=erased;let read=tags.slice();for(let i=0;i<k;i++){let pos=rem%3;rem=Math.floor(rem/3);read[i*3+pos]=null}for(let i=0;i<k;i++){let a=read.slice(i*3,i*3+3),q=a.indexOf(null);a[q]=a.reduce((s,t)=>s^(t??0),0);if(a.some((x,j)=>x!==tags[i*3+j]))throw Error("parity");}patterns++}}}
return {tests,zero,ambiguity,patterns}
}
console.log(JSON.stringify(localAudit(),null,2));
