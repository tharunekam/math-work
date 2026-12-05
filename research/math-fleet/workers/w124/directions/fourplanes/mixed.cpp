// Nine complete direction orbits plus freely placed individual six-blocks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using Block = std::array<int,6>;
struct Mixed {
    static constexpr int core = 9;
    std::mt19937_64 rng;
    int n, cost=0, best=1000000;
    int code[66][66]{}, fixed[165]{}, singles[165]{}, exact[66][66]{};
    std::vector<Block> rows, best_rows;
    std::string path;
    Mixed(int n,int seed,std::string path):rng(seed),n(n),rows(n),path(path) {
        for (auto &r:code) std::fill(std::begin(r),std::end(r),-1);
        int index=0;
        for (int p=0;p<66;++p) for (int q=0;q<p;++q) if (code[p][q]<0) {
            for (int t=0;t<13;++t) { int u=shift(p,t),v=shift(q,t); code[u][v]=code[v][u]=index; }
            ++index;
        }
        assert(index==165);
    }
    static int shift(int p,int t) { return p==65 ? 65 : 13*(p/13)+(p%13+t)%13; }
    int pick(int k) {return int(rng()%k);}
    bool legal(int r,int j,int p) {
        if (p==65) return r==4 && j==5;
        if (r==4 && p/13!=j) return false;
        if (r<4 && p/13==r/2) return false;
        for (int i=0;i<6;++i) if (i!=j) {
            int q=rows[r][i];
            if (p==q || (p/13<2 && p/13==q/13)) return false;
        }
        return true;
    }
    void pair(int r,int p,int q,int delta) {
        int c=code[p][q];
        int &a=std::min(p,q)==p ? exact[p][q] : exact[q][p];
        if (r<core) {
            if (delta>0) {
                cost+=5*fixed[c]+singles[c];
                ++fixed[c];
            } else {
                --fixed[c];
                cost-=5*fixed[c]+singles[c];
            }
        } else {
            singles[c]+=delta;
            if (delta>0) cost+=fixed[c]+a++;
            else cost-=fixed[c]+--a;
        }
    }
    void reset() {
        std::fill(std::begin(fixed),std::end(fixed),0);
        std::fill(std::begin(singles),std::end(singles),0);
        for (auto &row:exact) std::fill(std::begin(row),std::end(row),0);
        cost=0;
        for (int r=0;r<n;++r) for (int i=0;i<6;++i) for (int j=0;j<i;++j) pair(r,rows[r][i],rows[r][j],1);
    }
    void put(int r,int j,int p) {
        int previous=rows[r][j];
        for (int k=0;k<6;++k) if (j!=k) {
            pair(r,previous,rows[r][k],-1); pair(r,p,rows[r][k],1);
        }
        rows[r][j]=p;
    }
    bool problematic(int r,int j) {
        int p=rows[r][j];
        for (int k=0;k<6;++k) if (j!=k) {
            int q=rows[r][k],c=code[p][q];
            if (r<core ? (fixed[c]>1 || singles[c]) : (fixed[c] || exact[std::min(p,q)][std::max(p,q)]>1)) return true;
        }
        return false;
    }
    void save(int e,int t) {
        best=cost;best_rows=rows;
        std::ofstream out(path+".new");
        for (int r=0;r<n;++r) for (int move=0;move<(r<core ? 13 : 1); ++move) {
            std::array<int,6> block=rows[r];
            for (int &v:block) v=1+shift(v,move);
            std::sort(block.begin(),block.end());
            for (int k=0;k<6;++k) out<<(k ? " " : "")<<block[k];
            out<<'\n';
        }
        out.close(); if (!out || std::rename((path+".new").c_str(),path.c_str())) std::exit(4);
        std::cout<<e<<' '<<t<<' '<<best<<'\n'<<std::flush;
    }
    void run(std::string input,int epochs,int attempts) {
        std::ifstream in(input);
        std::array<Block,10> base;
        for (auto &b:base) for (int &p:b) {in>>p;assert(in);--p;}
        for (int r=0;r<core;++r) rows[r]=base[r];
        for (int r=core;r<n;++r) {rows[r]=base.back();for(int &p:rows[r])p=shift(p,r-core);}
        reset();save(0,0);
        for (int epoch=0;epoch<epochs && best;++epoch) {
            rows=best_rows;reset();
            double peak=epoch%6==5 ? 2.8 : (epoch%3==2 ? 1.4 : 0.65);
            for (int step=0;step<attempts && best;++step) {
                int r=0,j=0;
                for (int probe=0;probe<22;++probe) {
                    r=pick(5) ? pick(n) : core+pick(n-core); j=pick(6);
                    if (r<4 && j<3)j+=3;
                    if (r==4 && j==5)j=pick(5);
                    if (problematic(r,j))break;
                }
                int old=rows[r][j], fresh=old;
                if (pick(7)) {
                    int cheapest=100000,ties=0;
                    for (int p=0;p<65;++p) if (p!=old && legal(r,j,p)) {
                        put(r,j,p);int trial=cost;put(r,j,old);
                        if (trial>cheapest)continue;
                        if (trial<cheapest){cheapest=trial;ties=0;}
                        if(pick(++ties)==0)fresh=p;
                    }
                } else {do {fresh=pick(65);} while(!legal(r,j,fresh));}
                int before=cost;
                put(r,j,fresh);
                double temp=0.04+peak*std::pow(1.-double(step)/attempts,2);
                if (cost>before && std::generate_canonical<double,53>(rng)>=std::exp((before-cost)/temp))put(r,j,old);
                if (cost<best)save(epoch,step);
            }
        }
    }
};
int main(int argc,char **argv){
    if(argc!=7)return 2;
    int outside=std::stoi(argv[1]);assert(outside>0 && outside<=13);
    Mixed search(9+outside,std::stoul(argv[2]),argv[6]);
    search.run(argv[3],std::stoi(argv[4]),std::stoi(argv[5]));
}
