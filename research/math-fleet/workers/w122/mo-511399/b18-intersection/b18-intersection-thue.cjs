'use strict';

const {spawnSync}=require('node:child_process');
const fs=require('node:fs');
const path=require('node:path');
const {strict:assert}=require('node:assert');

const seeds=[[47n,32n,31n],[16337n,11552n,481n]];
const divisors=[1n,2n,135241n,270482n];
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function root(n){
  if(n<0n)throw Error('Negative square candidate');
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const next=(x+n/x)/2n;if(next>=x)return x;x=next;}
}
function data([v,z,u]){
  const B=40n*v,C=40n*z-642n;
  assert.equal(v*v-2n*z*z,161n);
  assert.equal(u*u,321n+20n*z);
  assert.equal(B*B-4n*u*u*C,1081928n);
  return {v,z,u,B,C,coeff:[1n,0n,-2n*C-8n*u*u,8n*u*B,C*C-2n*B*B]};
}
function gpInput(){
  const lines=[];
  for(const [i,seed] of seeds.entries()){
    const {coeff}=data(seed);
    const poly=coeff.map((c,j)=>'('+c+')*x^'+(4-j)).join('+');
    lines.push('P='+poly+';if(!polisirreducible(P),error("reducible"));T=thueinit(P,1);');
    for(const g of divisors){
      // Quote the integers in the solution pairs to preserve arbitrary precision
      // when passing from PARI to JavaScript.
      lines.push('L=thue(T,'+g*g+');print("BEGIN '+i+' '+g+'");'+
        'for(k=1,#L,print(L[k][1]," ",L[k][2]));print("END");');
    }
  }
  lines.push('quit');
  return lines.join('\n')+'\n';
}
function lift(index,g,p,q){
  const {v,z,u,B,C}=data(seeds[index]);
  const A=p*p-C*q*q,D=B*q*q-2n*u*p*q;
  assert.equal(A*A-2n*D*D,g*g);
  if(q<=0n||!D||gcd(p,q)!==1n||gcd(A,D)!==g)return null;
  const r=A/g,s=D/g;
  assert.equal(r*r-2n*s*s,1n);
  const zz=z*(r*r+2n*s*s)+2n*v*r*s;
  const vv=v*(r*r+2n*s*s)+4n*z*r*s;
  assert.equal(vv*vv-2n*zz*zz,161n);
  if(zz<32n||(zz-32n)%1440n)return null;
  const b=(zz-32n)/1440n,uu=root(321n+20n*zz);
  if(uu*uu!==321n+20n*zz)return null;
  const linear=3600n*b+120n,quadratic=518400n*b*b+23040n*b+276n;
  assert.equal(8n*linear+1n,uu*uu);
  assert.equal(8n*quadratic+1n,vv*vv);
  return [String(b),String(uu),String(vv<0n?-vv:vv)];
}
function checkOutput(output){
  const lines=output.trim().split(/\r?\n/),rows=[],parameters=new Map();
  let cursor=0;
  for(const [i,seed] of seeds.entries()){
    const b=(seed[1]-32n)/1440n;
    parameters.set(String(b),[String(b),String(seed[2]),String(seed[0])]);
    for(const g of divisors){
      assert.equal(lines[cursor++],'BEGIN '+i+' '+g);
      const pairs=[];
      while(cursor<lines.length&&lines[cursor]!=='END'){
        const line=lines[cursor++].trim();assert.match(line,/^-?\d+ -?\d+$/);
        const pair=line.split(' ');pairs.push(pair);
        const hit=lift(i,g,...pair.map(BigInt));
        if(hit)parameters.set(hit[0],hit);
      }
      assert.equal(lines[cursor++],'END');
      rows.push({seed:i,g:String(g),rhs:String(g*g),solutions:pairs});
    }
  }
  assert.equal(cursor,lines.length);
  return {unconditional_thueinit_flag:1,rows,parameters:[...parameters.values()]};
}
module.exports={data,gpInput,lift,checkOutput};
if(require.main===module){
  const destination=process.argv[2]||'.';
  fs.mkdirSync(destination,{recursive:true});
  const r=spawnSync('gp',['-q','-f'],{input:gpInput(),encoding:'utf8',maxBuffer:32*1024*1024});
  if(r.error)throw r.error;
  fs.writeFileSync(path.join(destination,'pari-output.txt'),r.stdout+r.stderr);
  if(r.status!==0||/\*\*\*/.test(r.stderr))throw Error('PARI failed: '+r.stderr);
  const result=checkOutput(r.stdout);
  fs.writeFileSync(path.join(destination,'b18-certified.json'),JSON.stringify(result,null,2)+'\n');
  console.log(JSON.stringify(result));
}
