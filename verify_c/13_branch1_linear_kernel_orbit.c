// Linear-kernel Branch-1 configurations: C_b(x,y) = x^T S_y b, S: U2 -> Alt4(F2) (6-dim, pairs PR4).
#include <stdio.h>
#include <stdint.h>
#include <string.h>
static const int PR4[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static void amat(int s, uint8_t M[4]){ memset(M,0,4); for(int k=0;k<6;k++) if(s>>k&1){M[PR4[k][0]]|=1<<PR4[k][1]; M[PR4[k][1]]|=1<<PR4[k][0];} }
static int mv(const uint8_t M[4], int b){ int o=0; for(int i=0;i<4;i++) if(__builtin_parity(M[i]&b)) o|=1<<i; return o; }
static int rank4(const uint8_t r[4]){ uint8_t pv[4]={0}; int k=0; for(int i=0;i<4;i++){uint8_t v=r[i]; while(v){int b=31-__builtin_clz(v); if(pv[b]) v^=pv[b]; else {pv[b]=v;k++;break;}}} return k; }
static uint64_t Vset[700]; static int Vb[700][4]; static int nV=0;
int main(){
  // enumerate 4D subspaces of F2^6 via all bases (dedupe by element set)
  for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++)for(int d=c+1;d<64;d++){
    int bs[4]={a,b,c,d}; uint64_t set=0; int cnt=0; for(int s=0;s<16;s++){int x=0; for(int i=0;i<4;i++) if(s>>i&1) x^=bs[i]; if(!(set>>x&1)){set|=1ULL<<x;cnt++;}}
    if(cnt!=16) continue; int dup=0; for(int i=0;i<nV;i++) if(Vset[i]==set){dup=1;break;} if(dup) continue;
    // condition: each b!=0 killed by exactly one nonzero element of V
    int ok=1; for(int bb=1;bb<16&&ok;bb++){ int k=0; for(int x=1;x<64;x++) if(set>>x&1){uint8_t M[4]; amat(x,M); if(!mv(M,bb)) k++;} if(k!=1) ok=0; }
    if(!ok) continue; Vset[nV]=set; memcpy(Vb[nV],bs,sizeof bs); nV++; }
  printf("valid V subspaces: %d (of 651)\n", nV);
  // GL4 congruence orbits: S -> g^T S g
  int orb[700]; memset(orb,-1,sizeof orb); int norb=0;
  for(int i=0;i<nV;i++){ if(orb[i]>=0) continue; orb[i]=norb; int sz=0;
    for(int g=0; g<65536; g++){ uint8_t G[4]; for(int r=0;r<4;r++) G[r]=(g>>(4*r))&15; if(rank4(G)<4) continue;
      uint64_t img=0; for(int x=0;x<64;x++) if(Vset[i]>>x&1){ uint8_t M[4]; amat(x,M); // (g^T M g)_{pq} = G[p]^T M G[q]
        int y=0; for(int k=0;k<6;k++){int p=PR4[k][0],q=PR4[k][1]; if(__builtin_parity(mv(M,G[q]) & G[p])) y|=1<<k;} img|=1ULL<<y; }
      for(int j=0;j<nV;j++) if(Vset[j]==img && orb[j]<0){orb[j]=norb;} }
    for(int j=0;j<nV;j++) if(orb[j]==norb) sz++; printf("orbit %d: size %d, rep V#%d\n",norb,sz,i); norb++; }
  // encode rep 0 in ORB9 format: nibble i of C[r] has bit j = (S_{e_j})_{i,r}
  for(int o=0;o<norb;o++){ int i=0; while(orb[i]!=o) i++;
    uint16_t C[4]={0}; for(int r=0;r<4;r++) for(int ii=0;ii<4;ii++) for(int j=0;j<4;j++){ uint8_t M[4]; amat(Vb[i][j],M); if(M[ii]>>r&1) C[r]|=1u<<(4*ii+j); }
    printf("rep orbit %d: {0x%04x, 0x%04x, 0x%04x, 0x%04x}\n", o, C[0],C[1],C[2],C[3]);
    // code-convention checks: rank3 for all u, l1 linear, no common right kernel
    int l1[16]={0}, rk3=1; uint16_t rcommon=0xffff;
    for(int u=1;u<16;u++){ uint8_t rows[4]={0}; for(int r=0;r<4;r++) if(u>>r&1) for(int ii=0;ii<4;ii++) rows[ii]^=(C[r]>>(4*ii))&15;
      if(rank4(rows)!=3) rk3=0;
      for(int x=1;x<16;x++){uint8_t s=0; for(int ii=0;ii<4;ii++) if(x>>ii&1) s^=rows[ii]; if(!s){l1[u]=x;break;}}
      uint16_t rk=0; for(int y=1;y<16;y++){int z=1; for(int ii=0;ii<4;ii++) if(__builtin_parity(rows[ii]&y)) z=0; if(z) rk|=1u<<y;} rcommon&=rk; }
    int lin=1; for(int u=1;u<16;u++) for(int v=1;v<16;v++) if(u!=v && l1[u^v]!=(l1[u]^l1[v])) lin=0;
    int distinct=1; for(int u=1;u<16;u++) for(int v=u+1;v<16;v++) if(l1[u]==l1[v]) distinct=0;
    printf("  rank3_all=%d l1_linear=%d l1_distinct=%d common_right_kernel=%s\n", rk3, lin, distinct, (rcommon&0xfffe)?"YES":"no"); }
}
