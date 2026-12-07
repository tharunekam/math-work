"use strict";
const {progressionProduct}=require("./fast-residual-progression.cjs");
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function terminalWindow(N,m){
 const M=1n<<BigInt(m);
 if(N<3n||N%2n===0n||M<4n)throw Error("positive odd source and m>=2 required");
 const u=M-N%M,highestZ=(2n*N-1n)/(M-2n),first=(N+u)/M;
 const count=highestZ<u?0n:(highestZ-u)/M+1n;
 return {u,highestZ,first,count};
}
function properSourceSurvey(N,m,block=512){
 const {u,highestZ,first,count}=terminalWindow(N,m);
 if(count>BigInt(Number.MAX_SAFE_INTEGER))throw Error("split the interval before conversion");
 const r=progressionProduct(N,first,1n,Number(count),block);
 return {m,source:String(N),leastPositiveZ:String(u),highestZ:String(highestZ),first:String(first),count:String(count),block,...r,gcd:String(gcd(N,BigInt(r.residue)))};
}
module.exports={gcd,terminalWindow,properSourceSurvey};
