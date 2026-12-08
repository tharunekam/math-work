"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),plan=read("plan.json");
function verifyCharacter(i){const row=plan.characters[i],C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),d=BigInt(row.d);const norm=x=>{x%=C;return x<0n?x+C:x},gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};let a=C,b=norm(4n-d),u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error('denominator');let E=C**63n;for(const z of [2n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,10321n]){let n=1n;while(n*z<=C+1n)n*=z;E*=n}for(const x of row.tips)E*=BigInt(x);const t=norm(2n*(4n+d)*u),bits=E.toString(2);let A=1n,B=0n,F=0n,G=1n;for(const bit of bits){const h=(A+G)%C,i=(A*A+B*F)%C,j=B*h%C,k=F*h%C,l=(B*F+G*G)%C;if(bit==='1'){A=(i*t+j)%C;B=(-i)%C;F=(k*t+l)%C;G=(-k)%C}else{A=i;B=j;F=k;G=l}}const res=norm(A+G);return {d:row.d,bits:bits.length,trace:String(t),residue:String(res),gcd:String(gcd(C,res-2n))}}
const rows=read("matrix-characters.json");
assert.equal(rows.length,plan.characters.length);
for(let i=0;i<rows.length;i++){assert.deepEqual(verifyCharacter(i),rows[i]);assert.equal(rows[i].gcd,"1");}
console.log(rows.length,"unit character gcds");
