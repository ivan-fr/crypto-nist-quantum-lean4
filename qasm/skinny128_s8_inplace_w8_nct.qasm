OPENQASM 2.0;
include "qelib1.inc";
// circuit: skinny128_s8_inplace_w8_nct
// primitive: skinny128_s8
// n_bits: 8
// model: unitary_nct
// mapping: inplace_perm
// width: 8
// out_perm: 2,7,6,1,3,0,4,5
// metrics: w=8 t=0 td=0 toff=8 toff_d=4 and=0 and_dg=0 cnot=0 x=32 meas=0 fd=11 dyn_par=11 qiskit_d=11 td_x_w=32
qreg q[8];
x q[7];
x q[6];
x q[3];
x q[2];
ccx q[7],q[6],q[4];
ccx q[3],q[2],q[0];
x q[7];
x q[6];
x q[3];
x q[2];
x q[2];
x q[1];
x q[4];
x q[0];
ccx q[2],q[1],q[6];
ccx q[4],q[0],q[5];
x q[2];
x q[1];
x q[4];
x q[0];
x q[0];
x q[3];
x q[6];
x q[5];
ccx q[0],q[3],q[1];
ccx q[6],q[5],q[7];
x q[0];
x q[3];
x q[6];
x q[5];
x q[5];
x q[4];
x q[1];
x q[7];
ccx q[5],q[4],q[3];
ccx q[1],q[7],q[2];
x q[5];
x q[4];
x q[1];
x q[7];
