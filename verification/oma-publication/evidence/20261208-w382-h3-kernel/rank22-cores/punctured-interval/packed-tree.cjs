"use strict";
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function encodeTree(root) {
  const bytes=[];
  function writeAP(a,d){
    if(!Number.isInteger(a)||!Number.isInteger(d)||a<0||d<1||a+3*d>=90)throw Error("invalid progression");
    const id=a+90*(d-1);bytes.push(id&255,id>>>8);
  }
  function visit(t){
    if(t[0]===0){bytes.push(0);return;}
    if(t[0]===1){const m=t[1];if(!m.length||m.length>45)throw Error("invalid packing count");bytes.push(m.length);for(const [a,d] of m)writeAP(a,d);return;}
    if(t[0]===3){bytes.push(128);writeAP(t[1],t[2]);return;}
    if(t[0]!==2||t[3].length<1||t[3].length>4)throw Error("bad branch count");
    bytes.push(128+t[3].length);writeAP(t[1],t[2]);for(const x of t[3])visit(x);
  }
  visit(root);
  let out="";
  for(let i=0;i<bytes.length;i+=3){
    const a=bytes[i],b=bytes[i+1]||0,c=bytes[i+2]||0;
    out+=alphabet[a>>>2]+alphabet[((a&3)<<4)|(b>>>4)]+(i+1<bytes.length?alphabet[((b&15)<<2)|(c>>>6)]:"=")+(i+2<bytes.length?alphabet[c&63]:"=");
  }
  return out;
}
function decodeTree(raw) {
  if(!raw.length||raw.length%4||!/^[A-Za-z0-9+/]+={0,2}$/.test(raw))throw Error("invalid base64 witness");
  const bytes=[];
  for(let i=0;i<raw.length;i+=4){
    const [a,b,c,d]=raw.slice(i,i+4).split("").map(x=>alphabet.indexOf(x));
    bytes.push((a<<2)|(b>>>4));
    if(c>=0)bytes.push(((b&15)<<4)|(c>>>2));
    if(d>=0)bytes.push(((c&3)<<6)|d);
  }
  let i=0;
  function ap(){if(i+2>bytes.length)throw Error("short AP encoding");const v=bytes[i++]+256*bytes[i++];return [v%90,1+Math.floor(v/90)];}
  function read(){
    if(i>=bytes.length)throw Error("truncated subtree");
    const t=bytes[i++];
    if(!t)return [0];
    if(t<=45)return [1,Array.from({length:t},()=>ap())];
    if(t===128){const [a,d]=ap();return [3,a,d];}
    if(t<129||t>132)throw Error("unknown tag");
    const [a,d]=ap(),m=t-128;
    return [2,a,d,Array.from({length:m},()=>read())];
  }
  const t=read();
  if(i!==bytes.length)throw Error("extra certificate bytes");
  return t;
}
module.exports={encodeTree,decodeTree};